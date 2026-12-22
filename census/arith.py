"""A small, data-only fragment of Lean's Nat propositions.

Every operator, name and proof instruction is checked against this grammar.
The original proposition is sent to Lean even when a search heuristic is wrong.
"""
from dataclasses import dataclass
from itertools import product
import re


TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9_]*|[0-9]+|[∀∃,():+*/%^≠=≤≥<>∧∨→↔¬-]")
PRECEDENCE = {"↔": 20, "→": 25, "∨": 30, "∧": 35, "=": 50, "≠": 50,
              "<": 50, "≤": 50, ">": 50, "≥": 50, "+": 65, "-": 65,
              "*": 70, "/": 70, "%": 70, "^": 80}
BINARY = {
    "+": lambda x, y: x + y, "-": lambda x, y: max(x - y, 0), "*": lambda x, y: x * y,
    "/": lambda x, y: x // y if y else 0, "%": lambda x, y: x % y if y else x,
    "^": lambda x, y: x**y, "=": lambda x, y: x == y, "≠": lambda x, y: x != y,
    "<": lambda x, y: x < y, ">": lambda x, y: x > y, "≤": lambda x, y: x <= y,
    "≥": lambda x, y: x >= y, "∧": lambda x, y: x and y, "∨": lambda x, y: x or y,
    "→": lambda x, y: not x or y, "↔": lambda x, y: x == y}
RESERVED = set("by do let if then else def theorem axiom sorry import open match with where in "
               "macro unsafe run_cmd namespace section end example instance noncomputable "
               "partial structure inductive abbrev variable syntax Nat True False Prop Type".split())


def tokens(text):
    if len(text) > 2048:
        raise ValueError("Proposition too long")
    parts, i = [], 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        found = TOKEN.match(text, i)
        if not found or len(parts) >= 160:
            raise ValueError("Expected a supported Lean proposition")
        parts.append(found[0])
        i = found.end()
    return parts


def render(node, values=None):
    if not isinstance(node, tuple):
        return str((values or {}).get(node, node))
    if node[0] == "¬":
        return "(¬ " + render(node[1], values) + ")"
    return f"({render(node[1], values)} {node[0]} {render(node[2], values)})"


def evaluate(node, values):
    if not isinstance(node, tuple):
        return values[node] if isinstance(node, str) else node
    if node[0] == "¬":
        return not evaluate(node[1], values)
    x, y = evaluate(node[1], values), evaluate(node[2], values)
    result = BINARY[node[0]](x, y)
    if type(result) is int and result.bit_length() > 1024:
        raise ValueError("Arithmetic expression exceeds the search limit")
    return result


@dataclass(frozen=True)
class Formula:
    text: str
    groups: tuple
    body: tuple

    @property
    def names(self):
        return tuple(v for _, group in self.groups for v in group)

    @property
    def kinds(self):
        return tuple(k for k, group in self.groups for _ in group)


class Parser:
    def __init__(self, expression):
        self.items = tokens(expression)
        self.index = 0
        self.names = set()

    def peek(self):
        return self.items[self.index] if self.index < len(self.items) else None

    def take(self, expected=None):
        word = self.peek()
        if word is None or expected is not None and word != expected:
            raise ValueError("Incomplete or unsupported Lean expression")
        self.index += 1
        return word

    def expr(self, minimum=0):
        token = self.take()
        if token == "(":
            node, kind = self.expr()
            self.take(")")
        elif token == "¬":
            child, kind = self.expr(40)
            if kind != "prop":
                raise ValueError("Negation requires a proposition")
            node = ("¬", child)
        elif token in self.names:
            node, kind = token, "nat"
        elif token.isdigit() and len(token) <= 9:
            node, kind = int(token), "nat"
        else:
            raise ValueError("Expected a natural number or a bound variable")
        while PRECEDENCE.get(self.peek(), -1) >= minimum:
            op = self.take()
            prec = PRECEDENCE[op]
            right, rkind = self.expr(prec + (op not in ("^", "→", "∧", "∨", "↔")))
            need = "nat" if prec >= 50 else "prop"
            if kind != need or rkind != need:
                raise ValueError("Mismatched operand type")
            if op == "^" and (type(right) is not int or right > 12):
                raise ValueError("Use literal exponents of at most 12")
            node = (op, node, right)
            kind = "nat" if prec > 50 else "prop"
        return node, kind

    def parse(self):
        groups = []
        while self.peek() in ("∀", "∃"):
            kind = self.take()
            names = []
            while self.peek() != ":":
                name = self.take()
                if (not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]{0,20}", name)
                        or name in self.names or name in RESERVED or len(self.names) == 6):
                    raise ValueError("Use up to six distinct ASCII Nat binders")
                names.append(name)
                self.names.add(name)
            if not names:
                raise ValueError("Expected a binder")
            self.take(":")
            self.take("Nat")
            self.take(",")
            groups.append((kind, tuple(names)))
        node, kind = self.expr()
        if kind != "prop" or self.peek() is not None:
            raise ValueError("Expected one Nat proposition, with no trailing commands")
        # Reject nested powers that could make a closed decision enormous.
        evaluate(node, dict.fromkeys(self.names, 100000000))
        spaced = " ".join(self.items).replace(" ,", ",").replace("( ", "(").replace(" )", ")")
        return Formula(spaced, tuple(groups), node)


def ground(f, values):
    if (len(values) != len(f.names) or
            not all(type(v) is int and 0 <= v <= 1000000 for v in values)):
        return None
    env = dict(zip(f.names, values))
    truth = evaluate(f.body, env)
    if not values:
        return ("proved" if truth else "refuted"), "by decide"
    if set(f.kinds) == {"∃"} and truth:
        return "proved", "⟨" + ", ".join(map(str, values)) + ", by decide⟩"
    if set(f.kinds) == {"∀"} and not truth:
        term = " ".join(map(str, values))
        return ("refuted", "by\n  intro h\n  have bad := h " + term +
                "\n  exact (by decide : ¬ " + render(f.body, env) + ") bad")
    return None


def finite(f, bound, budget):
    if len(set(f.kinds)) > 1:
        return None, {"checked": 0}
    count = 0
    for values in product(range(bound + 1), repeat=len(f.names)):
        if count == budget:
            break
        count += 1
        result = ground(f, values)
        if result:
            return result, {"checked": count, "values": list(values)}
    return None, {"checked": count, "bound": bound}


def residue(f):
    """Polynomial congruences with a small constant modulus."""
    if not f.names or set(f.kinds) != {"∀"} or f.body[0] != "=":
        return None
    _, left, right = f.body
    if not isinstance(left, tuple) or left[0] != "%" or type(left[2]) is not int:
        return None
    m = left[2]
    if not 2 <= m <= 16 or m ** len(f.names) > 64:
        return None
    rules = []

    def reduce(node):
        if type(node) is int:
            return True
        if type(node) is str:
            return True
        op, x, y = node
        if op not in ("+", "*", "^"):
            return False
        lemma = {"+": "add_mod", "*": "mul_mod", "^": "pow_mod"}[op]
        rule = "Census.power_mod" if op == "^" else "Nat." + lemma
        rules.append(f"{rule} {render(x)} {render(y)} {m}")
        return reduce(x) and reduce(y)

    if not reduce(left[1]):
        return None
    if isinstance(right, tuple) and right[:1] == ("%",) and right[2] == m:
        if not reduce(right[1]):
            return None
    elif type(right) is not int:
        return None
    if any(not evaluate(f.body, dict(zip(f.names, vs)))
           for vs in product(range(m), repeat=len(f.names))):
        return None
    lines = ["by", "  intro " + " ".join(f.names)]
    if rules:
        lines.append("  rw [" + ", ".join(dict.fromkeys(rules)) + "]")
    for i, name in enumerate(f.names):
        options = " ∨ ".join(f"{name} % {m} = {k}" for k in range(m))
        lines.append(f"  have case{i} : {options} := by")
        lines.append(f"    have h := Nat.mod_lt {name} (by decide : 0 < {m})")
        lines.append("    omega")
    steps = [f"rcases case{i} with " + " | ".join([f"h{i}"] * m)
             for i in range(len(f.names))]
    steps.append("rw [" + ", ".join(f"h{i}" for i in range(len(f.names))) + "]")
    steps.append("decide")
    lines.append("  " + " <;> ".join(steps))
    return "\n".join(lines)


def plans(f):
    if not f.groups:
        return {}
    recipes = {"linear": "by\n  intros\n  omega",
               "normalize": ("by\n  intros\n  simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, "
                             "Nat.add_comm, Nat.add_left_comm, Nat.mul_assoc, Nat.mul_comm, "
                             "Nat.mul_left_comm] <;> omega"),
               "simplify": "by\n  intros\n  simp_all +arith"}
    special = residue(f)
    if special:
        recipes = {"residues": special, **recipes}
    if set(f.kinds) == {"∀"} and len(f.names) == 1:
        recipes["induction"] = ("by\n  intro " + f.names[0] + "\n  induction " + f.names[0] +
                                " <;> simp_all [Nat.mul_succ, Nat.succ_mul, Nat.pow_succ] <;> omega")
    if len(f.groups) == 2 and f.kinds == ("∀", "∃"):
        x = f.names[0]
        for term in (x, x+" + 1", "2 * "+x, x+" * "+x, x+" - 1", "0"):
            recipes["witness " + term] = f"by\n  intro {x}\n  refine ⟨{term}, ?_⟩\n  omega"
    return recipes
