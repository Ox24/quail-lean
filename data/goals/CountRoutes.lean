import Census.TourCount
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

open Census.Tournament Census.Tournament.Count

private theorem branch_backToRoot (s : State) (d k : Nat) {v0 v1 v2 v3 v4 total : Nat}
    (h0 : tree backToRoot (d+1) k (pull s (0,1)) = v0)
    (h1 : tree backToRoot (d+1) k (pull s (1,2)) = v1)
    (h2 : tree backToRoot (d+1) k (pull s (1,3)) = v2)
    (h3 : tree backToRoot (d+1) k (pull s (2,0)) = v3)
    (h4 : tree backToRoot (d+1) k (pull s (3,0)) = v4)
    (eq : credit backToRoot d s + [v0, v1, v2, v3, v4].sum = total) :
    tree backToRoot d (k+1) s = total := by
  rw [tree]
  change credit backToRoot d s + [tree backToRoot (d+1) k (pull s (0,1)),
    tree backToRoot (d+1) k (pull s (1,2)),
    tree backToRoot (d+1) k (pull s (1,3)),
    tree backToRoot (d+1) k (pull s (2,0)),
    tree backToRoot (d+1) k (pull s (3,0))].sum = total
  rw [h0, h1, h2, h3, h4]
  exact eq

private theorem backToRoot_1 : tree backToRoot 4 1 [0, 0, 0, 4] = 0 :=
  by decide

private theorem backToRoot_2 : tree backToRoot 4 1 [0, 4, 0, 4] = 0 :=
  by decide

private theorem backToRoot_3 : tree backToRoot 4 1 [0, 0, 0, 0] = 0 :=
  by decide

private theorem backToRoot_4 : tree backToRoot 3 2 [0, 0, 0, 4] = 0 :=
  branch_backToRoot [0, 0, 0, 4] 3 1 backToRoot_1 backToRoot_1 backToRoot_2 backToRoot_1 backToRoot_3 (by decide)

private theorem backToRoot_5 : tree backToRoot 4 1 [4, 4, 0, 4] = 0 :=
  by decide

private theorem backToRoot_6 : tree backToRoot 4 1 [0, 4, 0, 0] = 0 :=
  by decide

private theorem backToRoot_7 : tree backToRoot 3 2 [0, 4, 0, 4] = 0 :=
  branch_backToRoot [0, 4, 0, 4] 3 1 backToRoot_5 backToRoot_1 backToRoot_2 backToRoot_2 backToRoot_6 (by decide)

private theorem backToRoot_8 : tree backToRoot 3 2 [0, 0, 0, 0] = 0 :=
  branch_backToRoot [0, 0, 0, 0] 3 1 backToRoot_3 backToRoot_3 backToRoot_3 backToRoot_3 backToRoot_3 (by decide)

private theorem backToRoot_9 : tree backToRoot 2 3 [0, 0, 0, 4] = 0 :=
  branch_backToRoot [0, 0, 0, 4] 2 2 backToRoot_4 backToRoot_4 backToRoot_7 backToRoot_4 backToRoot_8 (by decide)

private theorem backToRoot_10 : tree backToRoot 4 1 [4, 0, 0, 4] = 0 :=
  by decide

private theorem backToRoot_11 : tree backToRoot 4 1 [4, 4, 4, 4] = 0 :=
  by decide

private theorem backToRoot_12 : tree backToRoot 3 2 [4, 4, 0, 4] = 0 :=
  branch_backToRoot [4, 4, 0, 4] 3 1 backToRoot_5 backToRoot_10 backToRoot_5 backToRoot_11 backToRoot_5 (by decide)

private theorem backToRoot_13 : tree backToRoot 4 1 [4, 4, 0, 0] = 0 :=
  by decide

private theorem backToRoot_14 : tree backToRoot 3 2 [0, 4, 0, 0] = 0 :=
  branch_backToRoot [0, 4, 0, 0] 3 1 backToRoot_13 backToRoot_3 backToRoot_3 backToRoot_6 backToRoot_6 (by decide)

private theorem backToRoot_15 : tree backToRoot 2 3 [0, 4, 0, 4] = 0 :=
  branch_backToRoot [0, 4, 0, 4] 2 2 backToRoot_12 backToRoot_4 backToRoot_7 backToRoot_7 backToRoot_14 (by decide)

private theorem backToRoot_16 : tree backToRoot 2 3 [0, 0, 0, 0] = 0 :=
  branch_backToRoot [0, 0, 0, 0] 2 2 backToRoot_8 backToRoot_8 backToRoot_8 backToRoot_8 backToRoot_8 (by decide)

private theorem backToRoot_17 : tree backToRoot 1 4 [0, 0, 0, 4] = 0 :=
  branch_backToRoot [0, 0, 0, 4] 1 3 backToRoot_9 backToRoot_9 backToRoot_15 backToRoot_9 backToRoot_16 (by decide)

private theorem backToRoot_18 : tree backToRoot 4 1 [1, 0, 0, 4] = 0 :=
  by decide

private theorem backToRoot_19 : tree backToRoot 4 1 [1, 4, 0, 4] = 0 :=
  by decide

private theorem backToRoot_20 : tree backToRoot 4 1 [1, 0, 1, 4] = 0 :=
  by decide

private theorem backToRoot_21 : tree backToRoot 4 1 [1, 0, 0, 1] = 0 :=
  by decide

private theorem backToRoot_22 : tree backToRoot 3 2 [1, 0, 0, 4] = 0 :=
  branch_backToRoot [1, 0, 0, 4] 3 1 backToRoot_1 backToRoot_18 backToRoot_19 backToRoot_20 backToRoot_21 (by decide)

private theorem backToRoot_23 : tree backToRoot 4 1 [1, 4, 1, 4] = 0 :=
  by decide

private theorem backToRoot_24 : tree backToRoot 4 1 [1, 4, 0, 1] = 0 :=
  by decide

private theorem backToRoot_25 : tree backToRoot 3 2 [1, 4, 0, 4] = 0 :=
  branch_backToRoot [1, 4, 0, 4] 3 1 backToRoot_5 backToRoot_18 backToRoot_19 backToRoot_23 backToRoot_24 (by decide)

private theorem backToRoot_26 : tree backToRoot 4 1 [0, 0, 1, 4] = 0 :=
  by decide

private theorem backToRoot_27 : tree backToRoot 4 1 [1, 1, 1, 4] = 0 :=
  by decide

private theorem backToRoot_28 : tree backToRoot 4 1 [1, 0, 1, 1] = 0 :=
  by decide

private theorem backToRoot_29 : tree backToRoot 3 2 [1, 0, 1, 4] = 0 :=
  branch_backToRoot [1, 0, 1, 4] 3 1 backToRoot_26 backToRoot_27 backToRoot_23 backToRoot_20 backToRoot_28 (by decide)

private theorem backToRoot_30 : tree backToRoot 4 1 [0, 0, 0, 1] = 0 :=
  by decide

private theorem backToRoot_31 : tree backToRoot 4 1 [1, 1, 0, 1] = 0 :=
  by decide

private theorem backToRoot_32 : tree backToRoot 3 2 [1, 0, 0, 1] = 0 :=
  branch_backToRoot [1, 0, 0, 1] 3 1 backToRoot_30 backToRoot_21 backToRoot_31 backToRoot_28 backToRoot_21 (by decide)

private theorem backToRoot_33 : tree backToRoot 2 3 [1, 0, 0, 4] = 0 :=
  branch_backToRoot [1, 0, 0, 4] 2 2 backToRoot_4 backToRoot_22 backToRoot_25 backToRoot_29 backToRoot_32 (by decide)

private theorem backToRoot_34 : tree backToRoot 4 1 [4, 4, 1, 4] = 0 :=
  by decide

private theorem backToRoot_35 : tree backToRoot 4 1 [1, 4, 1, 1] = 0 :=
  by decide

private theorem backToRoot_36 : tree backToRoot 3 2 [1, 4, 1, 4] = 0 :=
  branch_backToRoot [1, 4, 1, 4] 3 1 backToRoot_34 backToRoot_27 backToRoot_23 backToRoot_23 backToRoot_35 (by decide)

private theorem backToRoot_37 : tree backToRoot 4 1 [4, 4, 0, 1] = 0 :=
  by decide

private theorem backToRoot_38 : tree backToRoot 3 2 [1, 4, 0, 1] = 0 :=
  branch_backToRoot [1, 4, 0, 1] 3 1 backToRoot_37 backToRoot_21 backToRoot_31 backToRoot_35 backToRoot_24 (by decide)

private theorem backToRoot_39 : tree backToRoot 2 3 [1, 4, 0, 4] = 0 :=
  branch_backToRoot [1, 4, 0, 4] 2 2 backToRoot_12 backToRoot_22 backToRoot_25 backToRoot_36 backToRoot_38 (by decide)

private theorem backToRoot_40 : tree backToRoot 4 1 [0, 1, 1, 4] = 0 :=
  by decide

private theorem backToRoot_41 : tree backToRoot 4 1 [0, 4, 1, 4] = 0 :=
  by decide

private theorem backToRoot_42 : tree backToRoot 4 1 [0, 0, 1, 0] = 0 :=
  by decide

private theorem backToRoot_43 : tree backToRoot 3 2 [0, 0, 1, 4] = 0 :=
  branch_backToRoot [0, 0, 1, 4] 3 1 backToRoot_26 backToRoot_40 backToRoot_41 backToRoot_1 backToRoot_42 (by decide)

private theorem backToRoot_44 : tree backToRoot 4 1 [1, 1, 1, 1] = 0 :=
  by decide

private theorem backToRoot_45 : tree backToRoot 3 2 [1, 1, 1, 4] = 0 :=
  branch_backToRoot [1, 1, 1, 4] 3 1 backToRoot_27 backToRoot_27 backToRoot_23 backToRoot_27 backToRoot_44 (by decide)

private theorem backToRoot_46 : tree backToRoot 4 1 [0, 0, 1, 1] = 0 :=
  by decide

private theorem backToRoot_47 : tree backToRoot 3 2 [1, 0, 1, 1] = 0 :=
  branch_backToRoot [1, 0, 1, 1] 3 1 backToRoot_46 backToRoot_44 backToRoot_44 backToRoot_28 backToRoot_28 (by decide)

private theorem backToRoot_48 : tree backToRoot 2 3 [1, 0, 1, 4] = 0 :=
  branch_backToRoot [1, 0, 1, 4] 2 2 backToRoot_43 backToRoot_45 backToRoot_36 backToRoot_29 backToRoot_47 (by decide)

private theorem backToRoot_49 : tree backToRoot 4 1 [0, 1, 0, 1] = 0 :=
  by decide

private theorem backToRoot_50 : tree backToRoot 3 2 [0, 0, 0, 1] = 0 :=
  branch_backToRoot [0, 0, 0, 1] 3 1 backToRoot_30 backToRoot_30 backToRoot_49 backToRoot_30 backToRoot_3 (by decide)

private theorem backToRoot_51 : tree backToRoot 3 2 [1, 1, 0, 1] = 0 :=
  branch_backToRoot [1, 1, 0, 1] 3 1 backToRoot_31 backToRoot_21 backToRoot_31 backToRoot_44 backToRoot_31 (by decide)

private theorem backToRoot_52 : tree backToRoot 2 3 [1, 0, 0, 1] = 0 :=
  branch_backToRoot [1, 0, 0, 1] 2 2 backToRoot_50 backToRoot_32 backToRoot_51 backToRoot_47 backToRoot_32 (by decide)

private theorem backToRoot_53 : tree backToRoot 1 4 [1, 0, 0, 4] = 0 :=
  branch_backToRoot [1, 0, 0, 4] 1 3 backToRoot_9 backToRoot_33 backToRoot_39 backToRoot_48 backToRoot_52 (by decide)

private theorem backToRoot_54 : tree backToRoot 4 1 [4, 0, 4, 4] = 0 :=
  by decide

private theorem backToRoot_55 : tree backToRoot 3 2 [4, 0, 0, 4] = 0 :=
  branch_backToRoot [4, 0, 0, 4] 3 1 backToRoot_1 backToRoot_10 backToRoot_5 backToRoot_54 backToRoot_10 (by decide)

private theorem backToRoot_56 : tree backToRoot 3 2 [4, 4, 4, 4] = 0 :=
  branch_backToRoot [4, 4, 4, 4] 3 1 backToRoot_11 backToRoot_11 backToRoot_11 backToRoot_11 backToRoot_11 (by decide)

private theorem backToRoot_57 : tree backToRoot 2 3 [4, 4, 0, 4] = 0 :=
  branch_backToRoot [4, 4, 0, 4] 2 2 backToRoot_12 backToRoot_55 backToRoot_12 backToRoot_56 backToRoot_12 (by decide)

private theorem backToRoot_58 : tree backToRoot 4 1 [4, 1, 1, 4] = 2 :=
  by decide

private theorem backToRoot_59 : tree backToRoot 3 2 [4, 4, 1, 4] = 2 :=
  branch_backToRoot [4, 4, 1, 4] 3 1 backToRoot_34 backToRoot_58 backToRoot_34 backToRoot_11 backToRoot_34 (by decide)

private theorem backToRoot_60 : tree backToRoot 4 1 [4, 4, 1, 1] = 0 :=
  by decide

private theorem backToRoot_61 : tree backToRoot 3 2 [1, 4, 1, 1] = 0 :=
  branch_backToRoot [1, 4, 1, 1] 3 1 backToRoot_60 backToRoot_44 backToRoot_44 backToRoot_35 backToRoot_35 (by decide)

private theorem backToRoot_62 : tree backToRoot 2 3 [1, 4, 1, 4] = 2 :=
  branch_backToRoot [1, 4, 1, 4] 2 2 backToRoot_59 backToRoot_45 backToRoot_36 backToRoot_36 backToRoot_61 (by decide)

private theorem backToRoot_63 : tree backToRoot 4 1 [4, 0, 0, 1] = 0 :=
  by decide

private theorem backToRoot_64 : tree backToRoot 4 1 [4, 1, 0, 1] = 0 :=
  by decide

private theorem backToRoot_65 : tree backToRoot 4 1 [4, 4, 4, 1] = 0 :=
  by decide

private theorem backToRoot_66 : tree backToRoot 3 2 [4, 4, 0, 1] = 0 :=
  branch_backToRoot [4, 4, 0, 1] 3 1 backToRoot_37 backToRoot_63 backToRoot_64 backToRoot_65 backToRoot_5 (by decide)

private theorem backToRoot_67 : tree backToRoot 2 3 [1, 4, 0, 1] = 0 :=
  branch_backToRoot [1, 4, 0, 1] 2 2 backToRoot_66 backToRoot_32 backToRoot_51 backToRoot_61 backToRoot_38 (by decide)

private theorem backToRoot_68 : tree backToRoot 1 4 [1, 4, 0, 4] = 2 :=
  branch_backToRoot [1, 4, 0, 4] 1 3 backToRoot_57 backToRoot_33 backToRoot_39 backToRoot_62 backToRoot_67 (by decide)

private theorem backToRoot_69 : tree backToRoot 4 1 [0, 1, 0, 4] = 0 :=
  by decide

private theorem backToRoot_70 : tree backToRoot 4 1 [0, 1, 1, 0] = 0 :=
  by decide

private theorem backToRoot_71 : tree backToRoot 3 2 [0, 1, 1, 4] = 0 :=
  branch_backToRoot [0, 1, 1, 4] 3 1 backToRoot_27 backToRoot_40 backToRoot_41 backToRoot_69 backToRoot_70 (by decide)

private theorem backToRoot_72 : tree backToRoot 4 1 [0, 4, 1, 0] = 0 :=
  by decide

private theorem backToRoot_73 : tree backToRoot 3 2 [0, 4, 1, 4] = 0 :=
  branch_backToRoot [0, 4, 1, 4] 3 1 backToRoot_34 backToRoot_40 backToRoot_41 backToRoot_2 backToRoot_72 (by decide)

private theorem backToRoot_74 : tree backToRoot 3 2 [0, 0, 1, 0] = 0 :=
  branch_backToRoot [0, 0, 1, 0] 3 1 backToRoot_42 backToRoot_70 backToRoot_42 backToRoot_3 backToRoot_42 (by decide)

private theorem backToRoot_75 : tree backToRoot 2 3 [0, 0, 1, 4] = 0 :=
  branch_backToRoot [0, 0, 1, 4] 2 2 backToRoot_43 backToRoot_71 backToRoot_73 backToRoot_4 backToRoot_74 (by decide)

private theorem backToRoot_76 : tree backToRoot 3 2 [1, 1, 1, 1] = 0 :=
  branch_backToRoot [1, 1, 1, 1] 3 1 backToRoot_44 backToRoot_44 backToRoot_44 backToRoot_44 backToRoot_44 (by decide)

private theorem backToRoot_77 : tree backToRoot 2 3 [1, 1, 1, 4] = 0 :=
  branch_backToRoot [1, 1, 1, 4] 2 2 backToRoot_45 backToRoot_45 backToRoot_36 backToRoot_45 backToRoot_76 (by decide)

private theorem backToRoot_78 : tree backToRoot 4 1 [0, 1, 1, 1] = 0 :=
  by decide

private theorem backToRoot_79 : tree backToRoot 3 2 [0, 0, 1, 1] = 0 :=
  branch_backToRoot [0, 0, 1, 1] 3 1 backToRoot_46 backToRoot_78 backToRoot_78 backToRoot_30 backToRoot_42 (by decide)

private theorem backToRoot_80 : tree backToRoot 2 3 [1, 0, 1, 1] = 0 :=
  branch_backToRoot [1, 0, 1, 1] 2 2 backToRoot_79 backToRoot_76 backToRoot_76 backToRoot_47 backToRoot_47 (by decide)

private theorem backToRoot_81 : tree backToRoot 1 4 [1, 0, 1, 4] = 2 :=
  branch_backToRoot [1, 0, 1, 4] 1 3 backToRoot_75 backToRoot_77 backToRoot_62 backToRoot_48 backToRoot_80 (by decide)

private theorem backToRoot_82 : tree backToRoot 4 1 [0, 1, 0, 0] = 0 :=
  by decide

private theorem backToRoot_83 : tree backToRoot 3 2 [0, 1, 0, 1] = 0 :=
  branch_backToRoot [0, 1, 0, 1] 3 1 backToRoot_31 backToRoot_30 backToRoot_49 backToRoot_49 backToRoot_82 (by decide)

private theorem backToRoot_84 : tree backToRoot 2 3 [0, 0, 0, 1] = 0 :=
  branch_backToRoot [0, 0, 0, 1] 2 2 backToRoot_50 backToRoot_50 backToRoot_83 backToRoot_50 backToRoot_8 (by decide)

private theorem backToRoot_85 : tree backToRoot 2 3 [1, 1, 0, 1] = 0 :=
  branch_backToRoot [1, 1, 0, 1] 2 2 backToRoot_51 backToRoot_32 backToRoot_51 backToRoot_76 backToRoot_51 (by decide)

private theorem backToRoot_86 : tree backToRoot 1 4 [1, 0, 0, 1] = 0 :=
  branch_backToRoot [1, 0, 0, 1] 1 3 backToRoot_84 backToRoot_52 backToRoot_85 backToRoot_80 backToRoot_52 (by decide)

private theorem backToRoot_87 : tree backToRoot 0 5 [1, 0, 0, 4] = 4 :=
  branch_backToRoot [1, 0, 0, 4] 0 4 backToRoot_17 backToRoot_53 backToRoot_68 backToRoot_81 backToRoot_86 (by decide)

private theorem total_backToRoot : amount backToRoot = 4 := by
  rw [amount,volume_eq (p:=backToRoot) (by decide)]
  exact backToRoot_87

private def words_backToRoot : List Tournament.Word := [
  [(1, 2), (0, 1), (2, 0), (1, 3)],
  [(1, 2), (0, 1), (1, 3), (2, 0)],
  [(2, 0), (1, 2), (0, 1), (2, 0), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 0)]]

private theorem pair_backToRoot : TwoActions backToRoot :=
  effects words_backToRoot [3, 0, 0, 3] [3, 0, 3, 3] total_backToRoot rfl (by decide +kernel)

private theorem branch_sameSite (s : State) (d k : Nat) {v0 v1 v2 v3 v4 v5 total : Nat}
    (h0 : tree sameSite (d+1) k (pull s (0,1)) = v0)
    (h1 : tree sameSite (d+1) k (pull s (0,3)) = v1)
    (h2 : tree sameSite (d+1) k (pull s (3,1)) = v2)
    (h3 : tree sameSite (d+1) k (pull s (1,2)) = v3)
    (h4 : tree sameSite (d+1) k (pull s (2,0)) = v4)
    (h5 : tree sameSite (d+1) k (pull s (2,3)) = v5)
    (eq : credit sameSite d s + [v0, v1, v2, v3, v4, v5].sum = total) :
    tree sameSite d (k+1) s = total := by
  rw [tree]
  change credit sameSite d s + [tree sameSite (d+1) k (pull s (0,1)),
    tree sameSite (d+1) k (pull s (0,3)),
    tree sameSite (d+1) k (pull s (3,1)),
    tree sameSite (d+1) k (pull s (1,2)),
    tree sameSite (d+1) k (pull s (2,0)),
    tree sameSite (d+1) k (pull s (2,3))].sum = total
  rw [h0, h1, h2, h3, h4, h5]
  exact eq

private theorem sameSite_1 : tree sameSite 4 1 [0, 0, 3, 4] = 0 :=
  by decide

private theorem sameSite_2 : tree sameSite 4 1 [4, 0, 3, 4] = 0 :=
  by decide

private theorem sameSite_3 : tree sameSite 4 1 [0, 0, 3, 0] = 0 :=
  by decide

private theorem sameSite_4 : tree sameSite 4 1 [0, 3, 3, 4] = 0 :=
  by decide

private theorem sameSite_5 : tree sameSite 4 1 [0, 0, 0, 4] = 0 :=
  by decide

private theorem sameSite_6 : tree sameSite 4 1 [0, 0, 4, 4] = 0 :=
  by decide

private theorem sameSite_7 : tree sameSite 3 2 [0, 0, 3, 4] = 0 :=
  branch_sameSite [0, 0, 3, 4] 3 1 sameSite_1 sameSite_2 sameSite_3 sameSite_4 sameSite_5 sameSite_6 (by decide)

private theorem sameSite_8 : tree sameSite 4 1 [4, 0, 3, 0] = 0 :=
  by decide

private theorem sameSite_9 : tree sameSite 4 1 [4, 3, 3, 4] = 0 :=
  by decide

private theorem sameSite_10 : tree sameSite 4 1 [4, 0, 4, 4] = 0 :=
  by decide

private theorem sameSite_11 : tree sameSite 3 2 [4, 0, 3, 4] = 0 :=
  branch_sameSite [4, 0, 3, 4] 3 1 sameSite_1 sameSite_2 sameSite_8 sameSite_9 sameSite_10 sameSite_10 (by decide)

private theorem sameSite_12 : tree sameSite 4 1 [0, 3, 3, 0] = 0 :=
  by decide

private theorem sameSite_13 : tree sameSite 4 1 [0, 0, 0, 0] = 0 :=
  by decide

private theorem sameSite_14 : tree sameSite 3 2 [0, 0, 3, 0] = 0 :=
  branch_sameSite [0, 0, 3, 0] 3 1 sameSite_3 sameSite_3 sameSite_3 sameSite_12 sameSite_13 sameSite_13 (by decide)

private theorem sameSite_15 : tree sameSite 4 1 [3, 3, 3, 4] = 0 :=
  by decide

private theorem sameSite_16 : tree sameSite 4 1 [0, 3, 3, 3] = 0 :=
  by decide

private theorem sameSite_17 : tree sameSite 4 1 [0, 3, 0, 4] = 0 :=
  by decide

private theorem sameSite_18 : tree sameSite 4 1 [0, 3, 4, 4] = 0 :=
  by decide

private theorem sameSite_19 : tree sameSite 3 2 [0, 3, 3, 4] = 0 :=
  branch_sameSite [0, 3, 3, 4] 3 1 sameSite_15 sameSite_9 sameSite_16 sameSite_4 sameSite_17 sameSite_18 (by decide)

private theorem sameSite_20 : tree sameSite 4 1 [4, 0, 0, 4] = 0 :=
  by decide

private theorem sameSite_21 : tree sameSite 3 2 [0, 0, 0, 4] = 0 :=
  branch_sameSite [0, 0, 0, 4] 3 1 sameSite_5 sameSite_20 sameSite_13 sameSite_5 sameSite_5 sameSite_6 (by decide)

private theorem sameSite_22 : tree sameSite 4 1 [0, 0, 4, 0] = 0 :=
  by decide

private theorem sameSite_23 : tree sameSite 4 1 [0, 4, 4, 4] = 0 :=
  by decide

private theorem sameSite_24 : tree sameSite 3 2 [0, 0, 4, 4] = 0 :=
  branch_sameSite [0, 0, 4, 4] 3 1 sameSite_6 sameSite_10 sameSite_22 sameSite_23 sameSite_5 sameSite_6 (by decide)

private theorem sameSite_25 : tree sameSite 2 3 [0, 0, 3, 4] = 0 :=
  branch_sameSite [0, 0, 3, 4] 2 2 sameSite_7 sameSite_11 sameSite_14 sameSite_19 sameSite_21 sameSite_24 (by decide)

private theorem sameSite_26 : tree sameSite 4 1 [4, 3, 3, 0] = 0 :=
  by decide

private theorem sameSite_27 : tree sameSite 4 1 [4, 0, 4, 0] = 0 :=
  by decide

private theorem sameSite_28 : tree sameSite 4 1 [4, 0, 0, 0] = 0 :=
  by decide

private theorem sameSite_29 : tree sameSite 3 2 [4, 0, 3, 0] = 0 :=
  branch_sameSite [4, 0, 3, 0] 3 1 sameSite_3 sameSite_3 sameSite_8 sameSite_26 sameSite_27 sameSite_28 (by decide)

private theorem sameSite_30 : tree sameSite 4 1 [4, 3, 3, 3] = 0 :=
  by decide

private theorem sameSite_31 : tree sameSite 4 1 [4, 3, 4, 4] = 0 :=
  by decide

private theorem sameSite_32 : tree sameSite 3 2 [4, 3, 3, 4] = 0 :=
  branch_sameSite [4, 3, 3, 4] 3 1 sameSite_15 sameSite_9 sameSite_30 sameSite_9 sameSite_31 sameSite_31 (by decide)

private theorem sameSite_33 : tree sameSite 4 1 [4, 4, 4, 4] = 0 :=
  by decide

private theorem sameSite_34 : tree sameSite 3 2 [4, 0, 4, 4] = 0 :=
  branch_sameSite [4, 0, 4, 4] 3 1 sameSite_6 sameSite_10 sameSite_27 sameSite_33 sameSite_10 sameSite_10 (by decide)

private theorem sameSite_35 : tree sameSite 2 3 [4, 0, 3, 4] = 0 :=
  branch_sameSite [4, 0, 3, 4] 2 2 sameSite_7 sameSite_11 sameSite_29 sameSite_32 sameSite_34 sameSite_34 (by decide)

private theorem sameSite_36 : tree sameSite 4 1 [3, 3, 3, 0] = 0 :=
  by decide

private theorem sameSite_37 : tree sameSite 4 1 [0, 3, 0, 0] = 0 :=
  by decide

private theorem sameSite_38 : tree sameSite 3 2 [0, 3, 3, 0] = 0 :=
  branch_sameSite [0, 3, 3, 0] 3 1 sameSite_36 sameSite_12 sameSite_16 sameSite_12 sameSite_37 sameSite_37 (by decide)

private theorem sameSite_39 : tree sameSite 3 2 [0, 0, 0, 0] = 0 :=
  branch_sameSite [0, 0, 0, 0] 3 1 sameSite_13 sameSite_13 sameSite_13 sameSite_13 sameSite_13 sameSite_13 (by decide)

private theorem sameSite_40 : tree sameSite 2 3 [0, 0, 3, 0] = 0 :=
  branch_sameSite [0, 0, 3, 0] 2 2 sameSite_14 sameSite_14 sameSite_14 sameSite_38 sameSite_39 sameSite_39 (by decide)

private theorem sameSite_41 : tree sameSite 4 1 [3, 3, 3, 3] = 0 :=
  by decide

private theorem sameSite_42 : tree sameSite 4 1 [3, 3, 4, 4] = 0 :=
  by decide

private theorem sameSite_43 : tree sameSite 3 2 [3, 3, 3, 4] = 0 :=
  branch_sameSite [3, 3, 3, 4] 3 1 sameSite_15 sameSite_9 sameSite_41 sameSite_15 sameSite_15 sameSite_42 (by decide)

private theorem sameSite_44 : tree sameSite 4 1 [0, 3, 0, 3] = 0 :=
  by decide

private theorem sameSite_45 : tree sameSite 3 2 [0, 3, 3, 3] = 0 :=
  branch_sameSite [0, 3, 3, 3] 3 1 sameSite_41 sameSite_41 sameSite_16 sameSite_16 sameSite_44 sameSite_16 (by decide)

private theorem sameSite_46 : tree sameSite 4 1 [3, 3, 0, 4] = 0 :=
  by decide

private theorem sameSite_47 : tree sameSite 4 1 [4, 3, 0, 4] = 0 :=
  by decide

private theorem sameSite_48 : tree sameSite 3 2 [0, 3, 0, 4] = 0 :=
  branch_sameSite [0, 3, 0, 4] 3 1 sameSite_46 sameSite_47 sameSite_44 sameSite_5 sameSite_17 sameSite_18 (by decide)

private theorem sameSite_49 : tree sameSite 4 1 [0, 3, 4, 3] = 0 :=
  by decide

private theorem sameSite_50 : tree sameSite 3 2 [0, 3, 4, 4] = 0 :=
  branch_sameSite [0, 3, 4, 4] 3 1 sameSite_42 sameSite_31 sameSite_49 sameSite_23 sameSite_17 sameSite_18 (by decide)

private theorem sameSite_51 : tree sameSite 2 3 [0, 3, 3, 4] = 0 :=
  branch_sameSite [0, 3, 3, 4] 2 2 sameSite_43 sameSite_32 sameSite_45 sameSite_19 sameSite_48 sameSite_50 (by decide)

private theorem sameSite_52 : tree sameSite 3 2 [4, 0, 0, 4] = 0 :=
  branch_sameSite [4, 0, 0, 4] 3 1 sameSite_5 sameSite_20 sameSite_28 sameSite_20 sameSite_10 sameSite_10 (by decide)

private theorem sameSite_53 : tree sameSite 2 3 [0, 0, 0, 4] = 0 :=
  branch_sameSite [0, 0, 0, 4] 2 2 sameSite_21 sameSite_52 sameSite_39 sameSite_21 sameSite_21 sameSite_24 (by decide)

private theorem sameSite_54 : tree sameSite 4 1 [0, 4, 4, 0] = 0 :=
  by decide

private theorem sameSite_55 : tree sameSite 3 2 [0, 0, 4, 0] = 0 :=
  branch_sameSite [0, 0, 4, 0] 3 1 sameSite_22 sameSite_22 sameSite_22 sameSite_54 sameSite_13 sameSite_13 (by decide)

private theorem sameSite_56 : tree sameSite 4 1 [0, 4, 0, 4] = 0 :=
  by decide

private theorem sameSite_57 : tree sameSite 3 2 [0, 4, 4, 4] = 0 :=
  branch_sameSite [0, 4, 4, 4] 3 1 sameSite_33 sameSite_33 sameSite_23 sameSite_23 sameSite_56 sameSite_23 (by decide)

private theorem sameSite_58 : tree sameSite 2 3 [0, 0, 4, 4] = 0 :=
  branch_sameSite [0, 0, 4, 4] 2 2 sameSite_24 sameSite_34 sameSite_55 sameSite_57 sameSite_21 sameSite_24 (by decide)

private theorem sameSite_59 : tree sameSite 1 4 [0, 0, 3, 4] = 0 :=
  branch_sameSite [0, 0, 3, 4] 1 3 sameSite_25 sameSite_35 sameSite_40 sameSite_51 sameSite_53 sameSite_58 (by decide)

private theorem sameSite_60 : tree sameSite 4 1 [4, 3, 4, 0] = 0 :=
  by decide

private theorem sameSite_61 : tree sameSite 4 1 [4, 3, 0, 0] = 0 :=
  by decide

private theorem sameSite_62 : tree sameSite 3 2 [4, 3, 3, 0] = 0 :=
  branch_sameSite [4, 3, 3, 0] 3 1 sameSite_36 sameSite_12 sameSite_30 sameSite_26 sameSite_60 sameSite_61 (by decide)

private theorem sameSite_63 : tree sameSite 4 1 [4, 4, 4, 0] = 0 :=
  by decide

private theorem sameSite_64 : tree sameSite 3 2 [4, 0, 4, 0] = 0 :=
  branch_sameSite [4, 0, 4, 0] 3 1 sameSite_22 sameSite_22 sameSite_27 sameSite_63 sameSite_27 sameSite_28 (by decide)

private theorem sameSite_65 : tree sameSite 3 2 [4, 0, 0, 0] = 0 :=
  branch_sameSite [4, 0, 0, 0] 3 1 sameSite_13 sameSite_13 sameSite_28 sameSite_28 sameSite_27 sameSite_28 (by decide)

private theorem sameSite_66 : tree sameSite 2 3 [4, 0, 3, 0] = 0 :=
  branch_sameSite [4, 0, 3, 0] 2 2 sameSite_14 sameSite_14 sameSite_29 sameSite_62 sameSite_64 sameSite_65 (by decide)

private theorem sameSite_67 : tree sameSite 4 1 [4, 3, 4, 3] = 0 :=
  by decide

private theorem sameSite_68 : tree sameSite 3 2 [4, 3, 3, 3] = 0 :=
  branch_sameSite [4, 3, 3, 3] 3 1 sameSite_41 sameSite_41 sameSite_30 sameSite_30 sameSite_67 sameSite_30 (by decide)

private theorem sameSite_69 : tree sameSite 3 2 [4, 3, 4, 4] = 0 :=
  branch_sameSite [4, 3, 4, 4] 3 1 sameSite_42 sameSite_31 sameSite_67 sameSite_33 sameSite_31 sameSite_31 (by decide)

private theorem sameSite_70 : tree sameSite 2 3 [4, 3, 3, 4] = 0 :=
  branch_sameSite [4, 3, 3, 4] 2 2 sameSite_43 sameSite_32 sameSite_68 sameSite_32 sameSite_69 sameSite_69 (by decide)

private theorem sameSite_71 : tree sameSite 3 2 [4, 4, 4, 4] = 0 :=
  branch_sameSite [4, 4, 4, 4] 3 1 sameSite_33 sameSite_33 sameSite_33 sameSite_33 sameSite_33 sameSite_33 (by decide)

private theorem sameSite_72 : tree sameSite 2 3 [4, 0, 4, 4] = 0 :=
  branch_sameSite [4, 0, 4, 4] 2 2 sameSite_24 sameSite_34 sameSite_64 sameSite_71 sameSite_34 sameSite_34 (by decide)

private theorem sameSite_73 : tree sameSite 1 4 [4, 0, 3, 4] = 0 :=
  branch_sameSite [4, 0, 3, 4] 1 3 sameSite_25 sameSite_35 sameSite_66 sameSite_70 sameSite_72 sameSite_72 (by decide)

private theorem sameSite_74 : tree sameSite 4 1 [3, 3, 0, 0] = 0 :=
  by decide

private theorem sameSite_75 : tree sameSite 3 2 [3, 3, 3, 0] = 0 :=
  branch_sameSite [3, 3, 3, 0] 3 1 sameSite_36 sameSite_12 sameSite_41 sameSite_36 sameSite_36 sameSite_74 (by decide)

private theorem sameSite_76 : tree sameSite 3 2 [0, 3, 0, 0] = 0 :=
  branch_sameSite [0, 3, 0, 0] 3 1 sameSite_74 sameSite_37 sameSite_44 sameSite_13 sameSite_37 sameSite_37 (by decide)

private theorem sameSite_77 : tree sameSite 2 3 [0, 3, 3, 0] = 0 :=
  branch_sameSite [0, 3, 3, 0] 2 2 sameSite_75 sameSite_38 sameSite_45 sameSite_38 sameSite_76 sameSite_76 (by decide)

private theorem sameSite_78 : tree sameSite 2 3 [0, 0, 0, 0] = 0 :=
  branch_sameSite [0, 0, 0, 0] 2 2 sameSite_39 sameSite_39 sameSite_39 sameSite_39 sameSite_39 sameSite_39 (by decide)

private theorem sameSite_79 : tree sameSite 1 4 [0, 0, 3, 0] = 0 :=
  branch_sameSite [0, 0, 3, 0] 1 3 sameSite_40 sameSite_40 sameSite_40 sameSite_77 sameSite_78 sameSite_78 (by decide)

private theorem sameSite_80 : tree sameSite 3 2 [3, 3, 3, 3] = 0 :=
  branch_sameSite [3, 3, 3, 3] 3 1 sameSite_41 sameSite_41 sameSite_41 sameSite_41 sameSite_41 sameSite_41 (by decide)

private theorem sameSite_81 : tree sameSite 4 1 [3, 3, 4, 3] = 0 :=
  by decide

private theorem sameSite_82 : tree sameSite 4 1 [3, 4, 4, 4] = 2 :=
  by decide

private theorem sameSite_83 : tree sameSite 3 2 [3, 3, 4, 4] = 2 :=
  branch_sameSite [3, 3, 4, 4] 3 1 sameSite_42 sameSite_31 sameSite_81 sameSite_82 sameSite_15 sameSite_42 (by decide)

private theorem sameSite_84 : tree sameSite 2 3 [3, 3, 3, 4] = 2 :=
  branch_sameSite [3, 3, 3, 4] 2 2 sameSite_43 sameSite_32 sameSite_80 sameSite_43 sameSite_43 sameSite_83 (by decide)

private theorem sameSite_85 : tree sameSite 4 1 [3, 3, 0, 3] = 0 :=
  by decide

private theorem sameSite_86 : tree sameSite 4 1 [0, 0, 0, 3] = 0 :=
  by decide

private theorem sameSite_87 : tree sameSite 3 2 [0, 3, 0, 3] = 0 :=
  branch_sameSite [0, 3, 0, 3] 3 1 sameSite_85 sameSite_85 sameSite_44 sameSite_86 sameSite_44 sameSite_16 (by decide)

private theorem sameSite_88 : tree sameSite 2 3 [0, 3, 3, 3] = 0 :=
  branch_sameSite [0, 3, 3, 3] 2 2 sameSite_80 sameSite_80 sameSite_45 sameSite_45 sameSite_87 sameSite_45 (by decide)

private theorem sameSite_89 : tree sameSite 4 1 [3, 0, 0, 4] = 0 :=
  by decide

private theorem sameSite_90 : tree sameSite 3 2 [3, 3, 0, 4] = 0 :=
  branch_sameSite [3, 3, 0, 4] 3 1 sameSite_46 sameSite_47 sameSite_85 sameSite_89 sameSite_15 sameSite_42 (by decide)

private theorem sameSite_91 : tree sameSite 4 1 [4, 3, 0, 3] = 0 :=
  by decide

private theorem sameSite_92 : tree sameSite 3 2 [4, 3, 0, 4] = 0 :=
  branch_sameSite [4, 3, 0, 4] 3 1 sameSite_46 sameSite_47 sameSite_91 sameSite_20 sameSite_31 sameSite_31 (by decide)

private theorem sameSite_93 : tree sameSite 2 3 [0, 3, 0, 4] = 0 :=
  branch_sameSite [0, 3, 0, 4] 2 2 sameSite_90 sameSite_92 sameSite_87 sameSite_21 sameSite_48 sameSite_50 (by decide)

private theorem sameSite_94 : tree sameSite 4 1 [0, 4, 4, 3] = 0 :=
  by decide

private theorem sameSite_95 : tree sameSite 3 2 [0, 3, 4, 3] = 0 :=
  branch_sameSite [0, 3, 4, 3] 3 1 sameSite_81 sameSite_81 sameSite_49 sameSite_94 sameSite_44 sameSite_16 (by decide)

private theorem sameSite_96 : tree sameSite 2 3 [0, 3, 4, 4] = 2 :=
  branch_sameSite [0, 3, 4, 4] 2 2 sameSite_83 sameSite_69 sameSite_95 sameSite_57 sameSite_48 sameSite_50 (by decide)

private theorem sameSite_97 : tree sameSite 1 4 [0, 3, 3, 4] = 4 :=
  branch_sameSite [0, 3, 3, 4] 1 3 sameSite_84 sameSite_70 sameSite_88 sameSite_51 sameSite_93 sameSite_96 (by decide)

private theorem sameSite_98 : tree sameSite 2 3 [4, 0, 0, 4] = 0 :=
  branch_sameSite [4, 0, 0, 4] 2 2 sameSite_21 sameSite_52 sameSite_65 sameSite_52 sameSite_34 sameSite_34 (by decide)

private theorem sameSite_99 : tree sameSite 1 4 [0, 0, 0, 4] = 0 :=
  branch_sameSite [0, 0, 0, 4] 1 3 sameSite_53 sameSite_98 sameSite_78 sameSite_53 sameSite_53 sameSite_58 (by decide)

private theorem sameSite_100 : tree sameSite 4 1 [0, 4, 0, 0] = 0 :=
  by decide

private theorem sameSite_101 : tree sameSite 3 2 [0, 4, 4, 0] = 0 :=
  branch_sameSite [0, 4, 4, 0] 3 1 sameSite_63 sameSite_54 sameSite_23 sameSite_54 sameSite_100 sameSite_100 (by decide)

private theorem sameSite_102 : tree sameSite 2 3 [0, 0, 4, 0] = 0 :=
  branch_sameSite [0, 0, 4, 0] 2 2 sameSite_55 sameSite_55 sameSite_55 sameSite_101 sameSite_39 sameSite_39 (by decide)

private theorem sameSite_103 : tree sameSite 4 1 [4, 4, 0, 4] = 0 :=
  by decide

private theorem sameSite_104 : tree sameSite 3 2 [0, 4, 0, 4] = 0 :=
  branch_sameSite [0, 4, 0, 4] 3 1 sameSite_103 sameSite_103 sameSite_56 sameSite_5 sameSite_56 sameSite_23 (by decide)

private theorem sameSite_105 : tree sameSite 2 3 [0, 4, 4, 4] = 0 :=
  branch_sameSite [0, 4, 4, 4] 2 2 sameSite_71 sameSite_71 sameSite_57 sameSite_57 sameSite_104 sameSite_57 (by decide)

private theorem sameSite_106 : tree sameSite 1 4 [0, 0, 4, 4] = 0 :=
  branch_sameSite [0, 0, 4, 4] 1 3 sameSite_58 sameSite_72 sameSite_102 sameSite_105 sameSite_53 sameSite_58 (by decide)

private theorem sameSite_107 : tree sameSite 0 5 [0, 0, 3, 4] = 4 :=
  branch_sameSite [0, 0, 3, 4] 0 4 sameSite_59 sameSite_73 sameSite_79 sameSite_97 sameSite_99 sameSite_106 (by decide)

private theorem total_sameSite : amount sameSite = 4 := by
  rw [amount,volume_eq (p:=sameSite) (by decide)]
  exact sameSite_107

private def words_sameSite : List Tournament.Word := [
  [(1, 2), (2, 3), (0, 1), (1, 2)],
  [(1, 2), (0, 1), (2, 3), (1, 2)],
  [(2, 0), (1, 2), (2, 3), (0, 1), (1, 2)],
  [(2, 0), (1, 2), (0, 1), (2, 3), (1, 2)]]

private theorem pair_sameSite : TwoActions sameSite :=
  effects words_sameSite [2, 3, 2, 3] [2, 3, 3, 3] total_sameSite rfl (by decide +kernel)

private theorem branch_distinctSites (s : State) (d k : Nat) {v0 v1 v2 v3 v4 v5 v6 v7 v8 total : Nat}
    (h0 : tree distinctSites (d+1) k (pull s (0,1)) = v0)
    (h1 : tree distinctSites (d+1) k (pull s (0,4)) = v1)
    (h2 : tree distinctSites (d+1) k (pull s (4,1)) = v2)
    (h3 : tree distinctSites (d+1) k (pull s (1,2)) = v3)
    (h4 : tree distinctSites (d+1) k (pull s (1,3)) = v4)
    (h5 : tree distinctSites (d+1) k (pull s (2,0)) = v5)
    (h6 : tree distinctSites (d+1) k (pull s (2,4)) = v6)
    (h7 : tree distinctSites (d+1) k (pull s (3,0)) = v7)
    (h8 : tree distinctSites (d+1) k (pull s (3,2)) = v8)
    (eq : credit distinctSites d s + [v0, v1, v2, v3, v4, v5, v6, v7, v8].sum = total) :
    tree distinctSites d (k+1) s = total := by
  rw [tree]
  change credit distinctSites d s + [tree distinctSites (d+1) k (pull s (0,1)),
    tree distinctSites (d+1) k (pull s (0,4)),
    tree distinctSites (d+1) k (pull s (4,1)),
    tree distinctSites (d+1) k (pull s (1,2)),
    tree distinctSites (d+1) k (pull s (1,3)),
    tree distinctSites (d+1) k (pull s (2,0)),
    tree distinctSites (d+1) k (pull s (2,4)),
    tree distinctSites (d+1) k (pull s (3,0)),
    tree distinctSites (d+1) k (pull s (3,2))].sum = total
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  exact eq

private theorem distinctSites_1 : tree distinctSites 5 1 [0, 0, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_2 : tree distinctSites 5 1 [5, 0, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_3 : tree distinctSites 5 1 [0, 0, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_4 : tree distinctSites 5 1 [0, 4, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_5 : tree distinctSites 5 1 [0, 0, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_6 : tree distinctSites 5 1 [0, 0, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_7 : tree distinctSites 4 2 [0, 0, 0, 4, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 5] 4 1 distinctSites_1 distinctSites_2 distinctSites_3 distinctSites_1 distinctSites_4 distinctSites_1 distinctSites_5 distinctSites_6 distinctSites_6 (by decide)

private theorem distinctSites_8 : tree distinctSites 5 1 [5, 0, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_9 : tree distinctSites 5 1 [5, 4, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_10 : tree distinctSites 5 1 [5, 0, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_11 : tree distinctSites 5 1 [5, 0, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_12 : tree distinctSites 5 1 [5, 0, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_13 : tree distinctSites 4 2 [5, 0, 0, 4, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 4, 5] 4 1 distinctSites_1 distinctSites_2 distinctSites_8 distinctSites_2 distinctSites_9 distinctSites_10 distinctSites_10 distinctSites_11 distinctSites_12 (by decide)

private theorem distinctSites_14 : tree distinctSites 5 1 [0, 4, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_15 : tree distinctSites 5 1 [0, 0, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_16 : tree distinctSites 4 2 [0, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 0] 4 1 distinctSites_3 distinctSites_3 distinctSites_3 distinctSites_3 distinctSites_14 distinctSites_3 distinctSites_3 distinctSites_15 distinctSites_15 (by decide)

private theorem distinctSites_17 : tree distinctSites 5 1 [4, 4, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_18 : tree distinctSites 5 1 [0, 4, 0, 4, 4] = 0 :=
  by decide

private theorem distinctSites_19 : tree distinctSites 5 1 [0, 4, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_20 : tree distinctSites 5 1 [0, 4, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_21 : tree distinctSites 4 2 [0, 4, 0, 4, 5] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 5] 4 1 distinctSites_17 distinctSites_9 distinctSites_18 distinctSites_1 distinctSites_4 distinctSites_4 distinctSites_19 distinctSites_20 distinctSites_20 (by decide)

private theorem distinctSites_22 : tree distinctSites 5 1 [0, 0, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_23 : tree distinctSites 5 1 [0, 5, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_24 : tree distinctSites 5 1 [0, 0, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_25 : tree distinctSites 5 1 [0, 0, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_26 : tree distinctSites 4 2 [0, 0, 5, 4, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 4, 5] 4 1 distinctSites_5 distinctSites_10 distinctSites_22 distinctSites_23 distinctSites_19 distinctSites_1 distinctSites_5 distinctSites_24 distinctSites_25 (by decide)

private theorem distinctSites_27 : tree distinctSites 4 2 [0, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 5] 4 1 distinctSites_6 distinctSites_12 distinctSites_15 distinctSites_6 distinctSites_6 distinctSites_6 distinctSites_24 distinctSites_6 distinctSites_6 (by decide)

private theorem distinctSites_28 : tree distinctSites 3 3 [0, 0, 0, 4, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 5] 3 2 distinctSites_7 distinctSites_13 distinctSites_16 distinctSites_7 distinctSites_21 distinctSites_7 distinctSites_26 distinctSites_27 distinctSites_27 (by decide)

private theorem distinctSites_29 : tree distinctSites 5 1 [5, 4, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_30 : tree distinctSites 5 1 [5, 0, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_31 : tree distinctSites 5 1 [5, 0, 0, 5, 0] = 0 :=
  by decide

private theorem distinctSites_32 : tree distinctSites 5 1 [5, 0, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_33 : tree distinctSites 4 2 [5, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [5, 0, 0, 4, 0] 4 1 distinctSites_3 distinctSites_3 distinctSites_8 distinctSites_8 distinctSites_29 distinctSites_30 distinctSites_8 distinctSites_31 distinctSites_32 (by decide)

private theorem distinctSites_34 : tree distinctSites 5 1 [5, 4, 0, 4, 4] = 0 :=
  by decide

private theorem distinctSites_35 : tree distinctSites 5 1 [5, 4, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_36 : tree distinctSites 5 1 [5, 4, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_37 : tree distinctSites 5 1 [5, 4, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_38 : tree distinctSites 4 2 [5, 4, 0, 4, 5] = 0 :=
  branch_distinctSites [5, 4, 0, 4, 5] 4 1 distinctSites_17 distinctSites_9 distinctSites_34 distinctSites_2 distinctSites_9 distinctSites_35 distinctSites_35 distinctSites_36 distinctSites_37 (by decide)

private theorem distinctSites_39 : tree distinctSites 5 1 [5, 5, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_40 : tree distinctSites 5 1 [5, 0, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_41 : tree distinctSites 4 2 [5, 0, 5, 4, 5] = 0 :=
  branch_distinctSites [5, 0, 5, 4, 5] 4 1 distinctSites_5 distinctSites_10 distinctSites_30 distinctSites_39 distinctSites_35 distinctSites_10 distinctSites_10 distinctSites_40 distinctSites_40 (by decide)

private theorem distinctSites_42 : tree distinctSites 5 1 [0, 0, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_43 : tree distinctSites 5 1 [5, 5, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_44 : tree distinctSites 4 2 [5, 0, 0, 5, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 5, 5] 4 1 distinctSites_42 distinctSites_11 distinctSites_31 distinctSites_11 distinctSites_43 distinctSites_40 distinctSites_40 distinctSites_11 distinctSites_12 (by decide)

private theorem distinctSites_45 : tree distinctSites 5 1 [5, 0, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_46 : tree distinctSites 4 2 [5, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 0, 5] 4 1 distinctSites_6 distinctSites_12 distinctSites_32 distinctSites_12 distinctSites_12 distinctSites_45 distinctSites_45 distinctSites_11 distinctSites_12 (by decide)

private theorem distinctSites_47 : tree distinctSites 3 3 [5, 0, 0, 4, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 4, 5] 3 2 distinctSites_7 distinctSites_13 distinctSites_33 distinctSites_13 distinctSites_38 distinctSites_41 distinctSites_41 distinctSites_44 distinctSites_46 (by decide)

private theorem distinctSites_48 : tree distinctSites 5 1 [4, 4, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_49 : tree distinctSites 5 1 [0, 4, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_50 : tree distinctSites 4 2 [0, 4, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 0] 4 1 distinctSites_48 distinctSites_14 distinctSites_18 distinctSites_3 distinctSites_14 distinctSites_14 distinctSites_14 distinctSites_49 distinctSites_49 (by decide)

private theorem distinctSites_51 : tree distinctSites 4 2 [0, 0, 0, 0, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 0] 4 1 distinctSites_15 distinctSites_15 distinctSites_15 distinctSites_15 distinctSites_15 distinctSites_15 distinctSites_15 distinctSites_15 distinctSites_15 (by decide)

private theorem distinctSites_52 : tree distinctSites 3 3 [0, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 0] 3 2 distinctSites_16 distinctSites_16 distinctSites_16 distinctSites_16 distinctSites_50 distinctSites_16 distinctSites_16 distinctSites_51 distinctSites_51 (by decide)

private theorem distinctSites_53 : tree distinctSites 5 1 [4, 4, 0, 4, 4] = 0 :=
  by decide

private theorem distinctSites_54 : tree distinctSites 5 1 [4, 0, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_55 : tree distinctSites 5 1 [4, 4, 4, 4, 5] = 0 :=
  by decide

private theorem distinctSites_56 : tree distinctSites 5 1 [4, 4, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_57 : tree distinctSites 5 1 [4, 4, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_58 : tree distinctSites 4 2 [4, 4, 0, 4, 5] = 0 :=
  branch_distinctSites [4, 4, 0, 4, 5] 4 1 distinctSites_17 distinctSites_9 distinctSites_53 distinctSites_54 distinctSites_17 distinctSites_55 distinctSites_56 distinctSites_17 distinctSites_57 (by decide)

private theorem distinctSites_59 : tree distinctSites 5 1 [0, 0, 0, 4, 4] = 0 :=
  by decide

private theorem distinctSites_60 : tree distinctSites 5 1 [0, 4, 4, 4, 4] = 0 :=
  by decide

private theorem distinctSites_61 : tree distinctSites 5 1 [0, 4, 0, 0, 4] = 0 :=
  by decide

private theorem distinctSites_62 : tree distinctSites 4 2 [0, 4, 0, 4, 4] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 4] 4 1 distinctSites_53 distinctSites_53 distinctSites_18 distinctSites_59 distinctSites_18 distinctSites_18 distinctSites_60 distinctSites_61 distinctSites_61 (by decide)

private theorem distinctSites_63 : tree distinctSites 5 1 [0, 4, 5, 4, 4] = 0 :=
  by decide

private theorem distinctSites_64 : tree distinctSites 5 1 [0, 4, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_65 : tree distinctSites 5 1 [0, 4, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_66 : tree distinctSites 4 2 [0, 4, 5, 4, 5] = 0 :=
  branch_distinctSites [0, 4, 5, 4, 5] 4 1 distinctSites_56 distinctSites_35 distinctSites_63 distinctSites_23 distinctSites_19 distinctSites_4 distinctSites_19 distinctSites_64 distinctSites_65 (by decide)

private theorem distinctSites_67 : tree distinctSites 4 2 [0, 4, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 4, 0, 0, 5] 4 1 distinctSites_57 distinctSites_37 distinctSites_61 distinctSites_6 distinctSites_6 distinctSites_20 distinctSites_64 distinctSites_20 distinctSites_20 (by decide)

private theorem distinctSites_68 : tree distinctSites 3 3 [0, 4, 0, 4, 5] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 5] 3 2 distinctSites_58 distinctSites_38 distinctSites_62 distinctSites_7 distinctSites_21 distinctSites_21 distinctSites_66 distinctSites_67 distinctSites_67 (by decide)

private theorem distinctSites_69 : tree distinctSites 5 1 [0, 5, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_70 : tree distinctSites 5 1 [0, 4, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_71 : tree distinctSites 5 1 [0, 0, 5, 0, 0] = 0 :=
  by decide

private theorem distinctSites_72 : tree distinctSites 5 1 [0, 0, 5, 5, 0] = 0 :=
  by decide

private theorem distinctSites_73 : tree distinctSites 4 2 [0, 0, 5, 4, 0] = 0 :=
  branch_distinctSites [0, 0, 5, 4, 0] 4 1 distinctSites_22 distinctSites_22 distinctSites_22 distinctSites_69 distinctSites_70 distinctSites_3 distinctSites_3 distinctSites_71 distinctSites_72 (by decide)

private theorem distinctSites_74 : tree distinctSites 5 1 [0, 5, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_75 : tree distinctSites 5 1 [0, 5, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_76 : tree distinctSites 5 1 [0, 5, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_77 : tree distinctSites 4 2 [0, 5, 5, 4, 5] = 0 :=
  branch_distinctSites [0, 5, 5, 4, 5] 4 1 distinctSites_39 distinctSites_39 distinctSites_23 distinctSites_23 distinctSites_19 distinctSites_74 distinctSites_23 distinctSites_75 distinctSites_76 (by decide)

private theorem distinctSites_78 : tree distinctSites 4 2 [0, 0, 5, 0, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 0, 5] 4 1 distinctSites_24 distinctSites_45 distinctSites_71 distinctSites_75 distinctSites_24 distinctSites_6 distinctSites_24 distinctSites_24 distinctSites_25 (by decide)

private theorem distinctSites_79 : tree distinctSites 4 2 [0, 0, 5, 5, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 5, 5] 4 1 distinctSites_25 distinctSites_40 distinctSites_72 distinctSites_76 distinctSites_76 distinctSites_42 distinctSites_25 distinctSites_24 distinctSites_25 (by decide)

private theorem distinctSites_80 : tree distinctSites 3 3 [0, 0, 5, 4, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 4, 5] 3 2 distinctSites_26 distinctSites_41 distinctSites_73 distinctSites_77 distinctSites_66 distinctSites_7 distinctSites_26 distinctSites_78 distinctSites_79 (by decide)

private theorem distinctSites_81 : tree distinctSites 3 3 [0, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 5] 3 2 distinctSites_27 distinctSites_46 distinctSites_51 distinctSites_27 distinctSites_27 distinctSites_27 distinctSites_78 distinctSites_27 distinctSites_27 (by decide)

private theorem distinctSites_82 : tree distinctSites 2 4 [0, 0, 0, 4, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 5] 2 3 distinctSites_28 distinctSites_47 distinctSites_52 distinctSites_28 distinctSites_68 distinctSites_28 distinctSites_80 distinctSites_81 distinctSites_81 (by decide)

private theorem distinctSites_83 : tree distinctSites 5 1 [5, 4, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_84 : tree distinctSites 5 1 [5, 4, 0, 5, 0] = 0 :=
  by decide

private theorem distinctSites_85 : tree distinctSites 5 1 [5, 4, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_86 : tree distinctSites 4 2 [5, 4, 0, 4, 0] = 0 :=
  branch_distinctSites [5, 4, 0, 4, 0] 4 1 distinctSites_48 distinctSites_14 distinctSites_34 distinctSites_8 distinctSites_29 distinctSites_83 distinctSites_29 distinctSites_84 distinctSites_85 (by decide)

private theorem distinctSites_87 : tree distinctSites 5 1 [5, 5, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_88 : tree distinctSites 5 1 [5, 0, 5, 5, 0] = 0 :=
  by decide

private theorem distinctSites_89 : tree distinctSites 4 2 [5, 0, 5, 4, 0] = 0 :=
  branch_distinctSites [5, 0, 5, 4, 0] 4 1 distinctSites_22 distinctSites_22 distinctSites_30 distinctSites_87 distinctSites_83 distinctSites_30 distinctSites_8 distinctSites_88 distinctSites_88 (by decide)

private theorem distinctSites_90 : tree distinctSites 5 1 [0, 0, 0, 5, 0] = 0 :=
  by decide

private theorem distinctSites_91 : tree distinctSites 5 1 [5, 5, 0, 5, 0] = 0 :=
  by decide

private theorem distinctSites_92 : tree distinctSites 4 2 [5, 0, 0, 5, 0] = 0 :=
  branch_distinctSites [5, 0, 0, 5, 0] 4 1 distinctSites_90 distinctSites_90 distinctSites_31 distinctSites_31 distinctSites_91 distinctSites_88 distinctSites_31 distinctSites_31 distinctSites_32 (by decide)

private theorem distinctSites_93 : tree distinctSites 5 1 [5, 0, 5, 0, 0] = 0 :=
  by decide

private theorem distinctSites_94 : tree distinctSites 4 2 [5, 0, 0, 0, 0] = 0 :=
  branch_distinctSites [5, 0, 0, 0, 0] 4 1 distinctSites_15 distinctSites_15 distinctSites_32 distinctSites_32 distinctSites_32 distinctSites_93 distinctSites_32 distinctSites_31 distinctSites_32 (by decide)

private theorem distinctSites_95 : tree distinctSites 3 3 [5, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [5, 0, 0, 4, 0] 3 2 distinctSites_16 distinctSites_16 distinctSites_33 distinctSites_33 distinctSites_86 distinctSites_89 distinctSites_33 distinctSites_92 distinctSites_94 (by decide)

private theorem distinctSites_96 : tree distinctSites 5 1 [5, 0, 0, 4, 4] = 0 :=
  by decide

private theorem distinctSites_97 : tree distinctSites 5 1 [5, 4, 5, 4, 4] = 0 :=
  by decide

private theorem distinctSites_98 : tree distinctSites 5 1 [5, 4, 4, 4, 4] = 0 :=
  by decide

private theorem distinctSites_99 : tree distinctSites 5 1 [5, 4, 0, 5, 4] = 0 :=
  by decide

private theorem distinctSites_100 : tree distinctSites 5 1 [5, 4, 0, 0, 4] = 0 :=
  by decide

private theorem distinctSites_101 : tree distinctSites 4 2 [5, 4, 0, 4, 4] = 0 :=
  branch_distinctSites [5, 4, 0, 4, 4] 4 1 distinctSites_53 distinctSites_53 distinctSites_34 distinctSites_96 distinctSites_34 distinctSites_97 distinctSites_98 distinctSites_99 distinctSites_100 (by decide)

private theorem distinctSites_102 : tree distinctSites 5 1 [5, 4, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_103 : tree distinctSites 4 2 [5, 4, 5, 4, 5] = 0 :=
  branch_distinctSites [5, 4, 5, 4, 5] 4 1 distinctSites_56 distinctSites_35 distinctSites_97 distinctSites_39 distinctSites_35 distinctSites_35 distinctSites_35 distinctSites_102 distinctSites_102 (by decide)

private theorem distinctSites_104 : tree distinctSites 5 1 [4, 4, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_105 : tree distinctSites 4 2 [5, 4, 0, 5, 5] = 0 :=
  branch_distinctSites [5, 4, 0, 5, 5] 4 1 distinctSites_104 distinctSites_36 distinctSites_99 distinctSites_11 distinctSites_43 distinctSites_102 distinctSites_102 distinctSites_36 distinctSites_37 (by decide)

private theorem distinctSites_106 : tree distinctSites 5 1 [5, 4, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_107 : tree distinctSites 4 2 [5, 4, 0, 0, 5] = 0 :=
  branch_distinctSites [5, 4, 0, 0, 5] 4 1 distinctSites_57 distinctSites_37 distinctSites_100 distinctSites_12 distinctSites_12 distinctSites_106 distinctSites_106 distinctSites_36 distinctSites_37 (by decide)

private theorem distinctSites_108 : tree distinctSites 3 3 [5, 4, 0, 4, 5] = 0 :=
  branch_distinctSites [5, 4, 0, 4, 5] 3 2 distinctSites_58 distinctSites_38 distinctSites_101 distinctSites_13 distinctSites_38 distinctSites_103 distinctSites_103 distinctSites_105 distinctSites_107 (by decide)

private theorem distinctSites_109 : tree distinctSites 5 1 [5, 5, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_110 : tree distinctSites 4 2 [5, 5, 5, 4, 5] = 0 :=
  branch_distinctSites [5, 5, 5, 4, 5] 4 1 distinctSites_39 distinctSites_39 distinctSites_39 distinctSites_39 distinctSites_35 distinctSites_39 distinctSites_39 distinctSites_109 distinctSites_109 (by decide)

private theorem distinctSites_111 : tree distinctSites 4 2 [5, 0, 5, 5, 5] = 0 :=
  branch_distinctSites [5, 0, 5, 5, 5] 4 1 distinctSites_25 distinctSites_40 distinctSites_88 distinctSites_109 distinctSites_109 distinctSites_40 distinctSites_40 distinctSites_40 distinctSites_40 (by decide)

private theorem distinctSites_112 : tree distinctSites 3 3 [5, 0, 5, 4, 5] = 0 :=
  branch_distinctSites [5, 0, 5, 4, 5] 3 2 distinctSites_26 distinctSites_41 distinctSites_89 distinctSites_110 distinctSites_103 distinctSites_41 distinctSites_41 distinctSites_111 distinctSites_111 (by decide)

private theorem distinctSites_113 : tree distinctSites 5 1 [0, 5, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_114 : tree distinctSites 4 2 [0, 0, 0, 5, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 5, 5] 4 1 distinctSites_42 distinctSites_11 distinctSites_90 distinctSites_42 distinctSites_113 distinctSites_42 distinctSites_25 distinctSites_6 distinctSites_6 (by decide)

private theorem distinctSites_115 : tree distinctSites 5 1 [5, 5, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_116 : tree distinctSites 4 2 [5, 5, 0, 5, 5] = 0 :=
  branch_distinctSites [5, 5, 0, 5, 5] 4 1 distinctSites_43 distinctSites_43 distinctSites_43 distinctSites_11 distinctSites_43 distinctSites_109 distinctSites_109 distinctSites_43 distinctSites_115 (by decide)

private theorem distinctSites_117 : tree distinctSites 3 3 [5, 0, 0, 5, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 5, 5] 3 2 distinctSites_114 distinctSites_44 distinctSites_92 distinctSites_44 distinctSites_116 distinctSites_111 distinctSites_111 distinctSites_44 distinctSites_46 (by decide)

private theorem distinctSites_118 : tree distinctSites 5 1 [5, 5, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_119 : tree distinctSites 4 2 [5, 0, 5, 0, 5] = 0 :=
  branch_distinctSites [5, 0, 5, 0, 5] 4 1 distinctSites_24 distinctSites_45 distinctSites_93 distinctSites_118 distinctSites_45 distinctSites_45 distinctSites_45 distinctSites_40 distinctSites_40 (by decide)

private theorem distinctSites_120 : tree distinctSites 3 3 [5, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 0, 5] 3 2 distinctSites_27 distinctSites_46 distinctSites_94 distinctSites_46 distinctSites_46 distinctSites_119 distinctSites_119 distinctSites_44 distinctSites_46 (by decide)

private theorem distinctSites_121 : tree distinctSites 2 4 [5, 0, 0, 4, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 4, 5] 2 3 distinctSites_28 distinctSites_47 distinctSites_95 distinctSites_47 distinctSites_108 distinctSites_112 distinctSites_112 distinctSites_117 distinctSites_120 (by decide)

private theorem distinctSites_122 : tree distinctSites 5 1 [4, 0, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_123 : tree distinctSites 5 1 [4, 4, 4, 4, 0] = 0 :=
  by decide

private theorem distinctSites_124 : tree distinctSites 5 1 [4, 4, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_125 : tree distinctSites 4 2 [4, 4, 0, 4, 0] = 0 :=
  branch_distinctSites [4, 4, 0, 4, 0] 4 1 distinctSites_48 distinctSites_14 distinctSites_53 distinctSites_122 distinctSites_48 distinctSites_123 distinctSites_48 distinctSites_48 distinctSites_124 (by decide)

private theorem distinctSites_126 : tree distinctSites 4 2 [0, 4, 0, 0, 0] = 0 :=
  branch_distinctSites [0, 4, 0, 0, 0] 4 1 distinctSites_124 distinctSites_49 distinctSites_61 distinctSites_15 distinctSites_15 distinctSites_49 distinctSites_49 distinctSites_49 distinctSites_49 (by decide)

private theorem distinctSites_127 : tree distinctSites 3 3 [0, 4, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 0] 3 2 distinctSites_125 distinctSites_50 distinctSites_62 distinctSites_16 distinctSites_50 distinctSites_50 distinctSites_50 distinctSites_126 distinctSites_126 (by decide)

private theorem distinctSites_128 : tree distinctSites 3 3 [0, 0, 0, 0, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 0] 3 2 distinctSites_51 distinctSites_51 distinctSites_51 distinctSites_51 distinctSites_51 distinctSites_51 distinctSites_51 distinctSites_51 distinctSites_51 (by decide)

private theorem distinctSites_129 : tree distinctSites 2 4 [0, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 0] 2 3 distinctSites_52 distinctSites_52 distinctSites_52 distinctSites_52 distinctSites_127 distinctSites_52 distinctSites_52 distinctSites_128 distinctSites_128 (by decide)

private theorem distinctSites_130 : tree distinctSites 5 1 [4, 0, 0, 4, 4] = 0 :=
  by decide

private theorem distinctSites_131 : tree distinctSites 5 1 [4, 4, 4, 4, 4] = 0 :=
  by decide

private theorem distinctSites_132 : tree distinctSites 5 1 [4, 4, 0, 0, 4] = 0 :=
  by decide

private theorem distinctSites_133 : tree distinctSites 4 2 [4, 4, 0, 4, 4] = 0 :=
  branch_distinctSites [4, 4, 0, 4, 4] 4 1 distinctSites_53 distinctSites_53 distinctSites_53 distinctSites_130 distinctSites_53 distinctSites_131 distinctSites_131 distinctSites_53 distinctSites_132 (by decide)

private theorem distinctSites_134 : tree distinctSites 5 1 [4, 0, 4, 4, 5] = 0 :=
  by decide

private theorem distinctSites_135 : tree distinctSites 5 1 [4, 0, 5, 4, 5] = 0 :=
  by decide

private theorem distinctSites_136 : tree distinctSites 5 1 [4, 0, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_137 : tree distinctSites 4 2 [4, 0, 0, 4, 5] = 0 :=
  branch_distinctSites [4, 0, 0, 4, 5] 4 1 distinctSites_1 distinctSites_2 distinctSites_122 distinctSites_54 distinctSites_17 distinctSites_134 distinctSites_135 distinctSites_54 distinctSites_136 (by decide)

private theorem distinctSites_138 : tree distinctSites 5 1 [5, 4, 4, 4, 5] = 0 :=
  by decide

private theorem distinctSites_139 : tree distinctSites 4 2 [4, 4, 4, 4, 5] = 0 :=
  branch_distinctSites [4, 4, 4, 4, 5] 4 1 distinctSites_55 distinctSites_138 distinctSites_131 distinctSites_55 distinctSites_55 distinctSites_55 distinctSites_56 distinctSites_55 distinctSites_55 (by decide)

private theorem distinctSites_140 : tree distinctSites 5 1 [4, 4, 5, 4, 4] = 0 :=
  by decide

private theorem distinctSites_141 : tree distinctSites 5 1 [4, 5, 5, 4, 5] = 2 :=
  by decide

private theorem distinctSites_142 : tree distinctSites 5 1 [4, 4, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_143 : tree distinctSites 4 2 [4, 4, 5, 4, 5] = 2 :=
  branch_distinctSites [4, 4, 5, 4, 5] 4 1 distinctSites_56 distinctSites_35 distinctSites_140 distinctSites_141 distinctSites_56 distinctSites_55 distinctSites_56 distinctSites_56 distinctSites_142 (by decide)

private theorem distinctSites_144 : tree distinctSites 5 1 [4, 4, 4, 0, 5] = 0 :=
  by decide

private theorem distinctSites_145 : tree distinctSites 5 1 [4, 4, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_146 : tree distinctSites 4 2 [4, 4, 0, 0, 5] = 0 :=
  branch_distinctSites [4, 4, 0, 0, 5] 4 1 distinctSites_57 distinctSites_37 distinctSites_132 distinctSites_136 distinctSites_136 distinctSites_144 distinctSites_145 distinctSites_17 distinctSites_57 (by decide)

private theorem distinctSites_147 : tree distinctSites 3 3 [4, 4, 0, 4, 5] = 2 :=
  branch_distinctSites [4, 4, 0, 4, 5] 3 2 distinctSites_58 distinctSites_38 distinctSites_133 distinctSites_137 distinctSites_58 distinctSites_139 distinctSites_143 distinctSites_58 distinctSites_146 (by decide)

private theorem distinctSites_148 : tree distinctSites 5 1 [0, 0, 4, 4, 4] = 0 :=
  by decide

private theorem distinctSites_149 : tree distinctSites 5 1 [0, 0, 0, 0, 4] = 0 :=
  by decide

private theorem distinctSites_150 : tree distinctSites 4 2 [0, 0, 0, 4, 4] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 4] 4 1 distinctSites_59 distinctSites_130 distinctSites_3 distinctSites_59 distinctSites_18 distinctSites_59 distinctSites_148 distinctSites_149 distinctSites_149 (by decide)

private theorem distinctSites_151 : tree distinctSites 5 1 [0, 4, 4, 0, 4] = 0 :=
  by decide

private theorem distinctSites_152 : tree distinctSites 4 2 [0, 4, 4, 4, 4] = 0 :=
  branch_distinctSites [0, 4, 4, 4, 4] 4 1 distinctSites_131 distinctSites_131 distinctSites_60 distinctSites_60 distinctSites_60 distinctSites_18 distinctSites_60 distinctSites_151 distinctSites_60 (by decide)

private theorem distinctSites_153 : tree distinctSites 4 2 [0, 4, 0, 0, 4] = 0 :=
  branch_distinctSites [0, 4, 0, 0, 4] 4 1 distinctSites_132 distinctSites_132 distinctSites_61 distinctSites_149 distinctSites_149 distinctSites_61 distinctSites_151 distinctSites_61 distinctSites_61 (by decide)

private theorem distinctSites_154 : tree distinctSites 3 3 [0, 4, 0, 4, 4] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 4] 3 2 distinctSites_133 distinctSites_133 distinctSites_62 distinctSites_150 distinctSites_62 distinctSites_62 distinctSites_152 distinctSites_153 distinctSites_153 (by decide)

private theorem distinctSites_155 : tree distinctSites 5 1 [0, 5, 5, 4, 4] = 0 :=
  by decide

private theorem distinctSites_156 : tree distinctSites 5 1 [0, 4, 5, 0, 4] = 0 :=
  by decide

private theorem distinctSites_157 : tree distinctSites 5 1 [0, 4, 5, 5, 4] = 0 :=
  by decide

private theorem distinctSites_158 : tree distinctSites 4 2 [0, 4, 5, 4, 4] = 0 :=
  branch_distinctSites [0, 4, 5, 4, 4] 4 1 distinctSites_140 distinctSites_140 distinctSites_63 distinctSites_155 distinctSites_63 distinctSites_18 distinctSites_60 distinctSites_156 distinctSites_157 (by decide)

private theorem distinctSites_159 : tree distinctSites 4 2 [0, 4, 5, 0, 5] = 0 :=
  branch_distinctSites [0, 4, 5, 0, 5] 4 1 distinctSites_145 distinctSites_106 distinctSites_156 distinctSites_75 distinctSites_24 distinctSites_20 distinctSites_64 distinctSites_64 distinctSites_65 (by decide)

private theorem distinctSites_160 : tree distinctSites 5 1 [0, 4, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_161 : tree distinctSites 4 2 [0, 4, 5, 5, 5] = 0 :=
  branch_distinctSites [0, 4, 5, 5, 5] 4 1 distinctSites_142 distinctSites_102 distinctSites_157 distinctSites_76 distinctSites_76 distinctSites_160 distinctSites_65 distinctSites_64 distinctSites_65 (by decide)

private theorem distinctSites_162 : tree distinctSites 3 3 [0, 4, 5, 4, 5] = 2 :=
  branch_distinctSites [0, 4, 5, 4, 5] 3 2 distinctSites_143 distinctSites_103 distinctSites_158 distinctSites_77 distinctSites_66 distinctSites_21 distinctSites_66 distinctSites_159 distinctSites_161 (by decide)

private theorem distinctSites_163 : tree distinctSites 3 3 [0, 4, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 4, 0, 0, 5] 3 2 distinctSites_146 distinctSites_107 distinctSites_153 distinctSites_27 distinctSites_27 distinctSites_67 distinctSites_159 distinctSites_67 distinctSites_67 (by decide)

private theorem distinctSites_164 : tree distinctSites 2 4 [0, 4, 0, 4, 5] = 4 :=
  branch_distinctSites [0, 4, 0, 4, 5] 2 3 distinctSites_147 distinctSites_108 distinctSites_154 distinctSites_28 distinctSites_68 distinctSites_68 distinctSites_162 distinctSites_163 distinctSites_163 (by decide)

private theorem distinctSites_165 : tree distinctSites 5 1 [0, 5, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_166 : tree distinctSites 5 1 [0, 5, 5, 0, 0] = 0 :=
  by decide

private theorem distinctSites_167 : tree distinctSites 5 1 [0, 5, 5, 5, 0] = 0 :=
  by decide

private theorem distinctSites_168 : tree distinctSites 4 2 [0, 5, 5, 4, 0] = 0 :=
  branch_distinctSites [0, 5, 5, 4, 0] 4 1 distinctSites_87 distinctSites_69 distinctSites_23 distinctSites_69 distinctSites_70 distinctSites_165 distinctSites_165 distinctSites_166 distinctSites_167 (by decide)

private theorem distinctSites_169 : tree distinctSites 5 1 [4, 4, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_170 : tree distinctSites 5 1 [0, 4, 5, 0, 0] = 0 :=
  by decide

private theorem distinctSites_171 : tree distinctSites 5 1 [0, 4, 5, 5, 0] = 0 :=
  by decide

private theorem distinctSites_172 : tree distinctSites 4 2 [0, 4, 5, 4, 0] = 0 :=
  branch_distinctSites [0, 4, 5, 4, 0] 4 1 distinctSites_169 distinctSites_70 distinctSites_63 distinctSites_69 distinctSites_70 distinctSites_14 distinctSites_14 distinctSites_170 distinctSites_171 (by decide)

private theorem distinctSites_173 : tree distinctSites 4 2 [0, 0, 5, 0, 0] = 0 :=
  branch_distinctSites [0, 0, 5, 0, 0] 4 1 distinctSites_71 distinctSites_71 distinctSites_71 distinctSites_166 distinctSites_71 distinctSites_15 distinctSites_15 distinctSites_71 distinctSites_72 (by decide)

private theorem distinctSites_174 : tree distinctSites 4 2 [0, 0, 5, 5, 0] = 0 :=
  branch_distinctSites [0, 0, 5, 5, 0] 4 1 distinctSites_72 distinctSites_72 distinctSites_72 distinctSites_167 distinctSites_167 distinctSites_90 distinctSites_90 distinctSites_71 distinctSites_72 (by decide)

private theorem distinctSites_175 : tree distinctSites 3 3 [0, 0, 5, 4, 0] = 0 :=
  branch_distinctSites [0, 0, 5, 4, 0] 3 2 distinctSites_73 distinctSites_73 distinctSites_73 distinctSites_168 distinctSites_172 distinctSites_16 distinctSites_16 distinctSites_173 distinctSites_174 (by decide)

private theorem distinctSites_176 : tree distinctSites 5 1 [5, 5, 0, 4, 5] = 0 :=
  by decide

private theorem distinctSites_177 : tree distinctSites 5 1 [0, 5, 0, 0, 5] = 0 :=
  by decide

private theorem distinctSites_178 : tree distinctSites 4 2 [0, 5, 0, 4, 5] = 0 :=
  branch_distinctSites [0, 5, 0, 4, 5] 4 1 distinctSites_176 distinctSites_176 distinctSites_74 distinctSites_1 distinctSites_4 distinctSites_74 distinctSites_23 distinctSites_177 distinctSites_177 (by decide)

private theorem distinctSites_179 : tree distinctSites 4 2 [0, 5, 5, 0, 5] = 0 :=
  branch_distinctSites [0, 5, 5, 0, 5] 4 1 distinctSites_118 distinctSites_118 distinctSites_75 distinctSites_75 distinctSites_24 distinctSites_177 distinctSites_75 distinctSites_75 distinctSites_76 (by decide)

private theorem distinctSites_180 : tree distinctSites 4 2 [0, 5, 5, 5, 5] = 0 :=
  branch_distinctSites [0, 5, 5, 5, 5] 4 1 distinctSites_109 distinctSites_109 distinctSites_76 distinctSites_76 distinctSites_76 distinctSites_113 distinctSites_76 distinctSites_75 distinctSites_76 (by decide)

private theorem distinctSites_181 : tree distinctSites 3 3 [0, 5, 5, 4, 5] = 0 :=
  branch_distinctSites [0, 5, 5, 4, 5] 3 2 distinctSites_110 distinctSites_110 distinctSites_77 distinctSites_77 distinctSites_66 distinctSites_178 distinctSites_77 distinctSites_179 distinctSites_180 (by decide)

private theorem distinctSites_182 : tree distinctSites 3 3 [0, 0, 5, 0, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 0, 5] 3 2 distinctSites_78 distinctSites_119 distinctSites_173 distinctSites_179 distinctSites_78 distinctSites_27 distinctSites_78 distinctSites_78 distinctSites_79 (by decide)

private theorem distinctSites_183 : tree distinctSites 3 3 [0, 0, 5, 5, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 5, 5] 3 2 distinctSites_79 distinctSites_111 distinctSites_174 distinctSites_180 distinctSites_180 distinctSites_114 distinctSites_79 distinctSites_78 distinctSites_79 (by decide)

private theorem distinctSites_184 : tree distinctSites 2 4 [0, 0, 5, 4, 5] = 2 :=
  branch_distinctSites [0, 0, 5, 4, 5] 2 3 distinctSites_80 distinctSites_112 distinctSites_175 distinctSites_181 distinctSites_162 distinctSites_28 distinctSites_80 distinctSites_182 distinctSites_183 (by decide)

private theorem distinctSites_185 : tree distinctSites 2 4 [0, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 5] 2 3 distinctSites_81 distinctSites_120 distinctSites_128 distinctSites_81 distinctSites_81 distinctSites_81 distinctSites_182 distinctSites_81 distinctSites_81 (by decide)

private theorem distinctSites_186 : tree distinctSites 1 5 [0, 0, 0, 4, 5] = 6 :=
  branch_distinctSites [0, 0, 0, 4, 5] 1 4 distinctSites_82 distinctSites_121 distinctSites_129 distinctSites_82 distinctSites_164 distinctSites_82 distinctSites_184 distinctSites_185 distinctSites_185 (by decide)

private theorem distinctSites_187 : tree distinctSites 5 1 [5, 4, 5, 5, 0] = 0 :=
  by decide

private theorem distinctSites_188 : tree distinctSites 4 2 [5, 4, 5, 4, 0] = 0 :=
  branch_distinctSites [5, 4, 5, 4, 0] 4 1 distinctSites_169 distinctSites_70 distinctSites_97 distinctSites_87 distinctSites_83 distinctSites_83 distinctSites_29 distinctSites_187 distinctSites_187 (by decide)

private theorem distinctSites_189 : tree distinctSites 5 1 [4, 4, 0, 5, 0] = 0 :=
  by decide

private theorem distinctSites_190 : tree distinctSites 5 1 [0, 4, 0, 5, 0] = 0 :=
  by decide

private theorem distinctSites_191 : tree distinctSites 4 2 [5, 4, 0, 5, 0] = 0 :=
  branch_distinctSites [5, 4, 0, 5, 0] 4 1 distinctSites_189 distinctSites_190 distinctSites_99 distinctSites_31 distinctSites_91 distinctSites_187 distinctSites_84 distinctSites_84 distinctSites_85 (by decide)

private theorem distinctSites_192 : tree distinctSites 5 1 [5, 4, 5, 0, 0] = 0 :=
  by decide

private theorem distinctSites_193 : tree distinctSites 4 2 [5, 4, 0, 0, 0] = 0 :=
  branch_distinctSites [5, 4, 0, 0, 0] 4 1 distinctSites_124 distinctSites_49 distinctSites_100 distinctSites_32 distinctSites_32 distinctSites_192 distinctSites_85 distinctSites_84 distinctSites_85 (by decide)

private theorem distinctSites_194 : tree distinctSites 3 3 [5, 4, 0, 4, 0] = 0 :=
  branch_distinctSites [5, 4, 0, 4, 0] 3 2 distinctSites_125 distinctSites_50 distinctSites_101 distinctSites_33 distinctSites_86 distinctSites_188 distinctSites_86 distinctSites_191 distinctSites_193 (by decide)

private theorem distinctSites_195 : tree distinctSites 5 1 [5, 5, 0, 4, 0] = 0 :=
  by decide

private theorem distinctSites_196 : tree distinctSites 5 1 [5, 5, 5, 5, 0] = 0 :=
  by decide

private theorem distinctSites_197 : tree distinctSites 4 2 [5, 5, 5, 4, 0] = 0 :=
  branch_distinctSites [5, 5, 5, 4, 0] 4 1 distinctSites_87 distinctSites_69 distinctSites_39 distinctSites_87 distinctSites_83 distinctSites_87 distinctSites_195 distinctSites_196 distinctSites_196 (by decide)

private theorem distinctSites_198 : tree distinctSites 4 2 [5, 0, 5, 5, 0] = 0 :=
  branch_distinctSites [5, 0, 5, 5, 0] 4 1 distinctSites_72 distinctSites_72 distinctSites_88 distinctSites_196 distinctSites_196 distinctSites_88 distinctSites_31 distinctSites_88 distinctSites_88 (by decide)

private theorem distinctSites_199 : tree distinctSites 3 3 [5, 0, 5, 4, 0] = 0 :=
  branch_distinctSites [5, 0, 5, 4, 0] 3 2 distinctSites_73 distinctSites_73 distinctSites_89 distinctSites_197 distinctSites_188 distinctSites_89 distinctSites_33 distinctSites_198 distinctSites_198 (by decide)

private theorem distinctSites_200 : tree distinctSites 5 1 [0, 5, 0, 5, 0] = 0 :=
  by decide

private theorem distinctSites_201 : tree distinctSites 4 2 [0, 0, 0, 5, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 5, 0] 4 1 distinctSites_90 distinctSites_90 distinctSites_90 distinctSites_90 distinctSites_200 distinctSites_90 distinctSites_90 distinctSites_15 distinctSites_15 (by decide)

private theorem distinctSites_202 : tree distinctSites 5 1 [5, 5, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_203 : tree distinctSites 4 2 [5, 5, 0, 5, 0] = 0 :=
  branch_distinctSites [5, 5, 0, 5, 0] 4 1 distinctSites_91 distinctSites_200 distinctSites_43 distinctSites_31 distinctSites_91 distinctSites_196 distinctSites_91 distinctSites_91 distinctSites_202 (by decide)

private theorem distinctSites_204 : tree distinctSites 3 3 [5, 0, 0, 5, 0] = 0 :=
  branch_distinctSites [5, 0, 0, 5, 0] 3 2 distinctSites_201 distinctSites_201 distinctSites_92 distinctSites_92 distinctSites_203 distinctSites_198 distinctSites_92 distinctSites_92 distinctSites_94 (by decide)

private theorem distinctSites_205 : tree distinctSites 5 1 [5, 5, 5, 0, 0] = 0 :=
  by decide

private theorem distinctSites_206 : tree distinctSites 4 2 [5, 0, 5, 0, 0] = 0 :=
  branch_distinctSites [5, 0, 5, 0, 0] 4 1 distinctSites_71 distinctSites_71 distinctSites_93 distinctSites_205 distinctSites_93 distinctSites_93 distinctSites_32 distinctSites_88 distinctSites_88 (by decide)

private theorem distinctSites_207 : tree distinctSites 3 3 [5, 0, 0, 0, 0] = 0 :=
  branch_distinctSites [5, 0, 0, 0, 0] 3 2 distinctSites_51 distinctSites_51 distinctSites_94 distinctSites_94 distinctSites_94 distinctSites_206 distinctSites_94 distinctSites_92 distinctSites_94 (by decide)

private theorem distinctSites_208 : tree distinctSites 2 4 [5, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [5, 0, 0, 4, 0] 2 3 distinctSites_52 distinctSites_52 distinctSites_95 distinctSites_95 distinctSites_194 distinctSites_199 distinctSites_95 distinctSites_204 distinctSites_207 (by decide)

private theorem distinctSites_209 : tree distinctSites 5 1 [5, 0, 5, 4, 4] = 0 :=
  by decide

private theorem distinctSites_210 : tree distinctSites 5 1 [5, 0, 4, 4, 4] = 0 :=
  by decide

private theorem distinctSites_211 : tree distinctSites 5 1 [5, 0, 0, 5, 4] = 0 :=
  by decide

private theorem distinctSites_212 : tree distinctSites 5 1 [5, 0, 0, 0, 4] = 0 :=
  by decide

private theorem distinctSites_213 : tree distinctSites 4 2 [5, 0, 0, 4, 4] = 0 :=
  branch_distinctSites [5, 0, 0, 4, 4] 4 1 distinctSites_59 distinctSites_130 distinctSites_8 distinctSites_96 distinctSites_34 distinctSites_209 distinctSites_210 distinctSites_211 distinctSites_212 (by decide)

private theorem distinctSites_214 : tree distinctSites 5 1 [5, 5, 5, 4, 4] = 0 :=
  by decide

private theorem distinctSites_215 : tree distinctSites 5 1 [5, 4, 5, 5, 4] = 0 :=
  by decide

private theorem distinctSites_216 : tree distinctSites 4 2 [5, 4, 5, 4, 4] = 0 :=
  branch_distinctSites [5, 4, 5, 4, 4] 4 1 distinctSites_140 distinctSites_140 distinctSites_97 distinctSites_214 distinctSites_97 distinctSites_97 distinctSites_98 distinctSites_215 distinctSites_215 (by decide)

private theorem distinctSites_217 : tree distinctSites 5 1 [5, 4, 4, 5, 4] = 0 :=
  by decide

private theorem distinctSites_218 : tree distinctSites 4 2 [5, 4, 4, 4, 4] = 0 :=
  branch_distinctSites [5, 4, 4, 4, 4] 4 1 distinctSites_131 distinctSites_131 distinctSites_98 distinctSites_98 distinctSites_98 distinctSites_97 distinctSites_98 distinctSites_217 distinctSites_98 (by decide)

private theorem distinctSites_219 : tree distinctSites 5 1 [4, 4, 0, 5, 4] = 0 :=
  by decide

private theorem distinctSites_220 : tree distinctSites 5 1 [5, 5, 0, 5, 4] = 0 :=
  by decide

private theorem distinctSites_221 : tree distinctSites 4 2 [5, 4, 0, 5, 4] = 0 :=
  branch_distinctSites [5, 4, 0, 5, 4] 4 1 distinctSites_219 distinctSites_219 distinctSites_99 distinctSites_211 distinctSites_220 distinctSites_215 distinctSites_217 distinctSites_99 distinctSites_100 (by decide)

private theorem distinctSites_222 : tree distinctSites 5 1 [5, 4, 5, 0, 4] = 0 :=
  by decide

private theorem distinctSites_223 : tree distinctSites 5 1 [5, 4, 4, 0, 4] = 0 :=
  by decide

private theorem distinctSites_224 : tree distinctSites 4 2 [5, 4, 0, 0, 4] = 0 :=
  branch_distinctSites [5, 4, 0, 0, 4] 4 1 distinctSites_132 distinctSites_132 distinctSites_100 distinctSites_212 distinctSites_212 distinctSites_222 distinctSites_223 distinctSites_99 distinctSites_100 (by decide)

private theorem distinctSites_225 : tree distinctSites 3 3 [5, 4, 0, 4, 4] = 0 :=
  branch_distinctSites [5, 4, 0, 4, 4] 3 2 distinctSites_133 distinctSites_133 distinctSites_101 distinctSites_213 distinctSites_101 distinctSites_216 distinctSites_218 distinctSites_221 distinctSites_224 (by decide)

private theorem distinctSites_226 : tree distinctSites 4 2 [5, 4, 5, 5, 5] = 0 :=
  branch_distinctSites [5, 4, 5, 5, 5] 4 1 distinctSites_142 distinctSites_102 distinctSites_215 distinctSites_109 distinctSites_109 distinctSites_102 distinctSites_102 distinctSites_102 distinctSites_102 (by decide)

private theorem distinctSites_227 : tree distinctSites 3 3 [5, 4, 5, 4, 5] = 2 :=
  branch_distinctSites [5, 4, 5, 4, 5] 3 2 distinctSites_143 distinctSites_103 distinctSites_216 distinctSites_110 distinctSites_103 distinctSites_103 distinctSites_103 distinctSites_226 distinctSites_226 (by decide)

private theorem distinctSites_228 : tree distinctSites 5 1 [4, 0, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_229 : tree distinctSites 5 1 [4, 5, 0, 5, 5] = 0 :=
  by decide

private theorem distinctSites_230 : tree distinctSites 5 1 [4, 4, 4, 5, 5] = 0 :=
  by decide

private theorem distinctSites_231 : tree distinctSites 4 2 [4, 4, 0, 5, 5] = 0 :=
  branch_distinctSites [4, 4, 0, 5, 5] 4 1 distinctSites_104 distinctSites_36 distinctSites_219 distinctSites_228 distinctSites_229 distinctSites_230 distinctSites_142 distinctSites_17 distinctSites_57 (by decide)

private theorem distinctSites_232 : tree distinctSites 3 3 [5, 4, 0, 5, 5] = 0 :=
  branch_distinctSites [5, 4, 0, 5, 5] 3 2 distinctSites_231 distinctSites_105 distinctSites_221 distinctSites_44 distinctSites_116 distinctSites_226 distinctSites_226 distinctSites_105 distinctSites_107 (by decide)

private theorem distinctSites_233 : tree distinctSites 4 2 [5, 4, 5, 0, 5] = 0 :=
  branch_distinctSites [5, 4, 5, 0, 5] 4 1 distinctSites_145 distinctSites_106 distinctSites_222 distinctSites_118 distinctSites_45 distinctSites_106 distinctSites_106 distinctSites_102 distinctSites_102 (by decide)

private theorem distinctSites_234 : tree distinctSites 3 3 [5, 4, 0, 0, 5] = 0 :=
  branch_distinctSites [5, 4, 0, 0, 5] 3 2 distinctSites_146 distinctSites_107 distinctSites_224 distinctSites_46 distinctSites_46 distinctSites_233 distinctSites_233 distinctSites_105 distinctSites_107 (by decide)

private theorem distinctSites_235 : tree distinctSites 2 4 [5, 4, 0, 4, 5] = 6 :=
  branch_distinctSites [5, 4, 0, 4, 5] 2 3 distinctSites_147 distinctSites_108 distinctSites_225 distinctSites_47 distinctSites_108 distinctSites_227 distinctSites_227 distinctSites_232 distinctSites_234 (by decide)

private theorem distinctSites_236 : tree distinctSites 4 2 [5, 5, 5, 5, 5] = 0 :=
  branch_distinctSites [5, 5, 5, 5, 5] 4 1 distinctSites_109 distinctSites_109 distinctSites_109 distinctSites_109 distinctSites_109 distinctSites_109 distinctSites_109 distinctSites_109 distinctSites_109 (by decide)

private theorem distinctSites_237 : tree distinctSites 3 3 [5, 5, 5, 4, 5] = 0 :=
  branch_distinctSites [5, 5, 5, 4, 5] 3 2 distinctSites_110 distinctSites_110 distinctSites_110 distinctSites_110 distinctSites_103 distinctSites_110 distinctSites_110 distinctSites_236 distinctSites_236 (by decide)

private theorem distinctSites_238 : tree distinctSites 3 3 [5, 0, 5, 5, 5] = 0 :=
  branch_distinctSites [5, 0, 5, 5, 5] 3 2 distinctSites_79 distinctSites_111 distinctSites_198 distinctSites_236 distinctSites_236 distinctSites_111 distinctSites_111 distinctSites_111 distinctSites_111 (by decide)

private theorem distinctSites_239 : tree distinctSites 2 4 [5, 0, 5, 4, 5] = 2 :=
  branch_distinctSites [5, 0, 5, 4, 5] 2 3 distinctSites_80 distinctSites_112 distinctSites_199 distinctSites_237 distinctSites_227 distinctSites_112 distinctSites_112 distinctSites_238 distinctSites_238 (by decide)

private theorem distinctSites_240 : tree distinctSites 4 2 [0, 5, 0, 5, 5] = 0 :=
  branch_distinctSites [0, 5, 0, 5, 5] 4 1 distinctSites_43 distinctSites_43 distinctSites_113 distinctSites_42 distinctSites_113 distinctSites_113 distinctSites_76 distinctSites_177 distinctSites_177 (by decide)

private theorem distinctSites_241 : tree distinctSites 3 3 [0, 0, 0, 5, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 5, 5] 3 2 distinctSites_114 distinctSites_44 distinctSites_201 distinctSites_114 distinctSites_240 distinctSites_114 distinctSites_79 distinctSites_27 distinctSites_27 (by decide)

private theorem distinctSites_242 : tree distinctSites 4 2 [5, 5, 0, 0, 5] = 0 :=
  branch_distinctSites [5, 5, 0, 0, 5] 4 1 distinctSites_115 distinctSites_115 distinctSites_115 distinctSites_12 distinctSites_12 distinctSites_118 distinctSites_118 distinctSites_43 distinctSites_115 (by decide)

private theorem distinctSites_243 : tree distinctSites 3 3 [5, 5, 0, 5, 5] = 0 :=
  branch_distinctSites [5, 5, 0, 5, 5] 3 2 distinctSites_116 distinctSites_116 distinctSites_116 distinctSites_44 distinctSites_116 distinctSites_236 distinctSites_236 distinctSites_116 distinctSites_242 (by decide)

private theorem distinctSites_244 : tree distinctSites 2 4 [5, 0, 0, 5, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 5, 5] 2 3 distinctSites_241 distinctSites_117 distinctSites_204 distinctSites_117 distinctSites_243 distinctSites_238 distinctSites_238 distinctSites_117 distinctSites_120 (by decide)

private theorem distinctSites_245 : tree distinctSites 4 2 [5, 5, 5, 0, 5] = 0 :=
  branch_distinctSites [5, 5, 5, 0, 5] 4 1 distinctSites_118 distinctSites_118 distinctSites_118 distinctSites_118 distinctSites_45 distinctSites_118 distinctSites_118 distinctSites_109 distinctSites_109 (by decide)

private theorem distinctSites_246 : tree distinctSites 3 3 [5, 0, 5, 0, 5] = 0 :=
  branch_distinctSites [5, 0, 5, 0, 5] 3 2 distinctSites_78 distinctSites_119 distinctSites_206 distinctSites_245 distinctSites_119 distinctSites_119 distinctSites_119 distinctSites_111 distinctSites_111 (by decide)

private theorem distinctSites_247 : tree distinctSites 2 4 [5, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [5, 0, 0, 0, 5] 2 3 distinctSites_81 distinctSites_120 distinctSites_207 distinctSites_120 distinctSites_120 distinctSites_246 distinctSites_246 distinctSites_117 distinctSites_120 (by decide)

private theorem distinctSites_248 : tree distinctSites 1 5 [5, 0, 0, 4, 5] = 10 :=
  branch_distinctSites [5, 0, 0, 4, 5] 1 4 distinctSites_82 distinctSites_121 distinctSites_208 distinctSites_121 distinctSites_235 distinctSites_239 distinctSites_239 distinctSites_244 distinctSites_247 (by decide)

private theorem distinctSites_249 : tree distinctSites 5 1 [4, 0, 4, 4, 0] = 0 :=
  by decide

private theorem distinctSites_250 : tree distinctSites 5 1 [4, 0, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_251 : tree distinctSites 4 2 [4, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [4, 0, 0, 4, 0] 4 1 distinctSites_3 distinctSites_3 distinctSites_122 distinctSites_122 distinctSites_48 distinctSites_249 distinctSites_122 distinctSites_122 distinctSites_250 (by decide)

private theorem distinctSites_252 : tree distinctSites 5 1 [0, 4, 4, 4, 0] = 0 :=
  by decide

private theorem distinctSites_253 : tree distinctSites 4 2 [4, 4, 4, 4, 0] = 0 :=
  branch_distinctSites [4, 4, 4, 4, 0] 4 1 distinctSites_123 distinctSites_252 distinctSites_131 distinctSites_123 distinctSites_123 distinctSites_123 distinctSites_48 distinctSites_123 distinctSites_123 (by decide)

private theorem distinctSites_254 : tree distinctSites 5 1 [4, 4, 4, 0, 0] = 0 :=
  by decide

private theorem distinctSites_255 : tree distinctSites 4 2 [4, 4, 0, 0, 0] = 0 :=
  branch_distinctSites [4, 4, 0, 0, 0] 4 1 distinctSites_124 distinctSites_49 distinctSites_132 distinctSites_250 distinctSites_250 distinctSites_254 distinctSites_124 distinctSites_48 distinctSites_124 (by decide)

private theorem distinctSites_256 : tree distinctSites 3 3 [4, 4, 0, 4, 0] = 0 :=
  branch_distinctSites [4, 4, 0, 4, 0] 3 2 distinctSites_125 distinctSites_50 distinctSites_133 distinctSites_251 distinctSites_125 distinctSites_253 distinctSites_125 distinctSites_125 distinctSites_255 (by decide)

private theorem distinctSites_257 : tree distinctSites 3 3 [0, 4, 0, 0, 0] = 0 :=
  branch_distinctSites [0, 4, 0, 0, 0] 3 2 distinctSites_255 distinctSites_126 distinctSites_153 distinctSites_51 distinctSites_51 distinctSites_126 distinctSites_126 distinctSites_126 distinctSites_126 (by decide)

private theorem distinctSites_258 : tree distinctSites 2 4 [0, 4, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 0] 2 3 distinctSites_256 distinctSites_127 distinctSites_154 distinctSites_52 distinctSites_127 distinctSites_127 distinctSites_127 distinctSites_257 distinctSites_257 (by decide)

private theorem distinctSites_259 : tree distinctSites 2 4 [0, 0, 0, 0, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 0] 2 3 distinctSites_128 distinctSites_128 distinctSites_128 distinctSites_128 distinctSites_128 distinctSites_128 distinctSites_128 distinctSites_128 distinctSites_128 (by decide)

private theorem distinctSites_260 : tree distinctSites 1 5 [0, 0, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 0] 1 4 distinctSites_129 distinctSites_129 distinctSites_129 distinctSites_129 distinctSites_258 distinctSites_129 distinctSites_129 distinctSites_259 distinctSites_259 (by decide)

private theorem distinctSites_261 : tree distinctSites 5 1 [4, 0, 4, 4, 4] = 0 :=
  by decide

private theorem distinctSites_262 : tree distinctSites 5 1 [4, 0, 0, 0, 4] = 0 :=
  by decide

private theorem distinctSites_263 : tree distinctSites 4 2 [4, 0, 0, 4, 4] = 0 :=
  branch_distinctSites [4, 0, 0, 4, 4] 4 1 distinctSites_59 distinctSites_130 distinctSites_122 distinctSites_130 distinctSites_53 distinctSites_261 distinctSites_261 distinctSites_130 distinctSites_262 (by decide)

private theorem distinctSites_264 : tree distinctSites 4 2 [4, 4, 4, 4, 4] = 0 :=
  branch_distinctSites [4, 4, 4, 4, 4] 4 1 distinctSites_131 distinctSites_131 distinctSites_131 distinctSites_131 distinctSites_131 distinctSites_131 distinctSites_131 distinctSites_131 distinctSites_131 (by decide)

private theorem distinctSites_265 : tree distinctSites 5 1 [4, 4, 4, 0, 4] = 0 :=
  by decide

private theorem distinctSites_266 : tree distinctSites 4 2 [4, 4, 0, 0, 4] = 0 :=
  branch_distinctSites [4, 4, 0, 0, 4] 4 1 distinctSites_132 distinctSites_132 distinctSites_132 distinctSites_262 distinctSites_262 distinctSites_265 distinctSites_265 distinctSites_53 distinctSites_132 (by decide)

private theorem distinctSites_267 : tree distinctSites 3 3 [4, 4, 0, 4, 4] = 0 :=
  branch_distinctSites [4, 4, 0, 4, 4] 3 2 distinctSites_133 distinctSites_133 distinctSites_133 distinctSites_263 distinctSites_133 distinctSites_264 distinctSites_264 distinctSites_133 distinctSites_266 (by decide)

private theorem distinctSites_268 : tree distinctSites 5 1 [0, 0, 4, 4, 5] = 0 :=
  by decide

private theorem distinctSites_269 : tree distinctSites 5 1 [5, 0, 4, 4, 5] = 0 :=
  by decide

private theorem distinctSites_270 : tree distinctSites 4 2 [4, 0, 4, 4, 5] = 0 :=
  branch_distinctSites [4, 0, 4, 4, 5] 4 1 distinctSites_268 distinctSites_269 distinctSites_249 distinctSites_55 distinctSites_55 distinctSites_134 distinctSites_135 distinctSites_134 distinctSites_134 (by decide)

private theorem distinctSites_271 : tree distinctSites 5 1 [4, 0, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_272 : tree distinctSites 5 1 [4, 0, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_273 : tree distinctSites 4 2 [4, 0, 5, 4, 5] = 2 :=
  branch_distinctSites [4, 0, 5, 4, 5] 4 1 distinctSites_5 distinctSites_10 distinctSites_271 distinctSites_141 distinctSites_56 distinctSites_134 distinctSites_135 distinctSites_135 distinctSites_272 (by decide)

private theorem distinctSites_274 : tree distinctSites 5 1 [4, 0, 4, 0, 5] = 0 :=
  by decide

private theorem distinctSites_275 : tree distinctSites 5 1 [4, 0, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_276 : tree distinctSites 4 2 [4, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [4, 0, 0, 0, 5] 4 1 distinctSites_6 distinctSites_12 distinctSites_250 distinctSites_136 distinctSites_136 distinctSites_274 distinctSites_275 distinctSites_54 distinctSites_136 (by decide)

private theorem distinctSites_277 : tree distinctSites 3 3 [4, 0, 0, 4, 5] = 2 :=
  branch_distinctSites [4, 0, 0, 4, 5] 3 2 distinctSites_7 distinctSites_13 distinctSites_251 distinctSites_137 distinctSites_58 distinctSites_270 distinctSites_273 distinctSites_137 distinctSites_276 (by decide)

private theorem distinctSites_278 : tree distinctSites 5 1 [5, 4, 4, 5, 5] = 0 :=
  by decide

private theorem distinctSites_279 : tree distinctSites 4 2 [5, 4, 4, 4, 5] = 0 :=
  branch_distinctSites [5, 4, 4, 4, 5] 4 1 distinctSites_55 distinctSites_138 distinctSites_98 distinctSites_138 distinctSites_138 distinctSites_35 distinctSites_35 distinctSites_278 distinctSites_138 (by decide)

private theorem distinctSites_280 : tree distinctSites 3 3 [4, 4, 4, 4, 5] = 2 :=
  branch_distinctSites [4, 4, 4, 4, 5] 3 2 distinctSites_139 distinctSites_279 distinctSites_264 distinctSites_139 distinctSites_139 distinctSites_139 distinctSites_143 distinctSites_139 distinctSites_139 (by decide)

private theorem distinctSites_281 : tree distinctSites 5 1 [4, 5, 5, 4, 4] = 0 :=
  by decide

private theorem distinctSites_282 : tree distinctSites 5 1 [4, 4, 5, 5, 4] = 0 :=
  by decide

private theorem distinctSites_283 : tree distinctSites 4 2 [4, 4, 5, 4, 4] = 0 :=
  branch_distinctSites [4, 4, 5, 4, 4] 4 1 distinctSites_140 distinctSites_140 distinctSites_140 distinctSites_281 distinctSites_140 distinctSites_131 distinctSites_131 distinctSites_140 distinctSites_282 (by decide)

private theorem distinctSites_284 : tree distinctSites 5 1 [4, 5, 4, 4, 5] = 5 :=
  by decide

private theorem distinctSites_285 : tree distinctSites 5 1 [4, 5, 5, 5, 5] = 0 :=
  by decide

private theorem distinctSites_286 : tree distinctSites 4 2 [4, 5, 5, 4, 5] = 14 :=
  branch_distinctSites [4, 5, 5, 4, 5] 4 1 distinctSites_39 distinctSites_39 distinctSites_141 distinctSites_141 distinctSites_56 distinctSites_284 distinctSites_141 distinctSites_141 distinctSites_285 (by decide)

private theorem distinctSites_287 : tree distinctSites 4 2 [4, 4, 5, 5, 5] = 0 :=
  branch_distinctSites [4, 4, 5, 5, 5] 4 1 distinctSites_142 distinctSites_102 distinctSites_282 distinctSites_285 distinctSites_285 distinctSites_230 distinctSites_142 distinctSites_56 distinctSites_142 (by decide)

private theorem distinctSites_288 : tree distinctSites 3 3 [4, 4, 5, 4, 5] = 22 :=
  branch_distinctSites [4, 4, 5, 4, 5] 3 2 distinctSites_143 distinctSites_103 distinctSites_283 distinctSites_286 distinctSites_143 distinctSites_139 distinctSites_143 distinctSites_143 distinctSites_287 (by decide)

private theorem distinctSites_289 : tree distinctSites 5 1 [5, 4, 4, 0, 5] = 0 :=
  by decide

private theorem distinctSites_290 : tree distinctSites 4 2 [4, 4, 4, 0, 5] = 0 :=
  branch_distinctSites [4, 4, 4, 0, 5] 4 1 distinctSites_144 distinctSites_289 distinctSites_265 distinctSites_144 distinctSites_274 distinctSites_144 distinctSites_145 distinctSites_55 distinctSites_55 (by decide)

private theorem distinctSites_291 : tree distinctSites 5 1 [4, 4, 5, 0, 4] = 0 :=
  by decide

private theorem distinctSites_292 : tree distinctSites 5 1 [4, 5, 5, 0, 5] = 0 :=
  by decide

private theorem distinctSites_293 : tree distinctSites 4 2 [4, 4, 5, 0, 5] = 0 :=
  branch_distinctSites [4, 4, 5, 0, 5] 4 1 distinctSites_145 distinctSites_106 distinctSites_291 distinctSites_292 distinctSites_275 distinctSites_144 distinctSites_145 distinctSites_56 distinctSites_142 (by decide)

private theorem distinctSites_294 : tree distinctSites 3 3 [4, 4, 0, 0, 5] = 0 :=
  branch_distinctSites [4, 4, 0, 0, 5] 3 2 distinctSites_146 distinctSites_107 distinctSites_266 distinctSites_276 distinctSites_276 distinctSites_290 distinctSites_293 distinctSites_58 distinctSites_146 (by decide)

private theorem distinctSites_295 : tree distinctSites 2 4 [4, 4, 0, 4, 5] = 32 :=
  branch_distinctSites [4, 4, 0, 4, 5] 2 3 distinctSites_147 distinctSites_108 distinctSites_267 distinctSites_277 distinctSites_147 distinctSites_280 distinctSites_288 distinctSites_147 distinctSites_294 (by decide)

private theorem distinctSites_296 : tree distinctSites 5 1 [0, 0, 4, 4, 0] = 0 :=
  by decide

private theorem distinctSites_297 : tree distinctSites 5 1 [0, 0, 4, 0, 4] = 0 :=
  by decide

private theorem distinctSites_298 : tree distinctSites 4 2 [0, 0, 4, 4, 4] = 0 :=
  branch_distinctSites [0, 0, 4, 4, 4] 4 1 distinctSites_148 distinctSites_261 distinctSites_296 distinctSites_60 distinctSites_60 distinctSites_59 distinctSites_148 distinctSites_297 distinctSites_148 (by decide)

private theorem distinctSites_299 : tree distinctSites 4 2 [0, 0, 0, 0, 4] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 4] 4 1 distinctSites_149 distinctSites_262 distinctSites_15 distinctSites_149 distinctSites_149 distinctSites_149 distinctSites_297 distinctSites_149 distinctSites_149 (by decide)

private theorem distinctSites_300 : tree distinctSites 3 3 [0, 0, 0, 4, 4] = 0 :=
  branch_distinctSites [0, 0, 0, 4, 4] 3 2 distinctSites_150 distinctSites_263 distinctSites_16 distinctSites_150 distinctSites_62 distinctSites_150 distinctSites_298 distinctSites_299 distinctSites_299 (by decide)

private theorem distinctSites_301 : tree distinctSites 4 2 [0, 4, 4, 0, 4] = 0 :=
  branch_distinctSites [0, 4, 4, 0, 4] 4 1 distinctSites_265 distinctSites_265 distinctSites_151 distinctSites_151 distinctSites_297 distinctSites_61 distinctSites_151 distinctSites_151 distinctSites_60 (by decide)

private theorem distinctSites_302 : tree distinctSites 3 3 [0, 4, 4, 4, 4] = 0 :=
  branch_distinctSites [0, 4, 4, 4, 4] 3 2 distinctSites_264 distinctSites_264 distinctSites_152 distinctSites_152 distinctSites_152 distinctSites_62 distinctSites_152 distinctSites_301 distinctSites_152 (by decide)

private theorem distinctSites_303 : tree distinctSites 3 3 [0, 4, 0, 0, 4] = 0 :=
  branch_distinctSites [0, 4, 0, 0, 4] 3 2 distinctSites_266 distinctSites_266 distinctSites_153 distinctSites_299 distinctSites_299 distinctSites_153 distinctSites_301 distinctSites_153 distinctSites_153 (by decide)

private theorem distinctSites_304 : tree distinctSites 2 4 [0, 4, 0, 4, 4] = 0 :=
  branch_distinctSites [0, 4, 0, 4, 4] 2 3 distinctSites_267 distinctSites_267 distinctSites_154 distinctSites_300 distinctSites_154 distinctSites_154 distinctSites_302 distinctSites_303 distinctSites_303 (by decide)

private theorem distinctSites_305 : tree distinctSites 5 1 [0, 5, 0, 4, 4] = 0 :=
  by decide

private theorem distinctSites_306 : tree distinctSites 5 1 [0, 5, 4, 4, 4] = 0 :=
  by decide

private theorem distinctSites_307 : tree distinctSites 5 1 [0, 5, 5, 0, 4] = 0 :=
  by decide

private theorem distinctSites_308 : tree distinctSites 5 1 [0, 5, 5, 5, 4] = 0 :=
  by decide

private theorem distinctSites_309 : tree distinctSites 4 2 [0, 5, 5, 4, 4] = 0 :=
  branch_distinctSites [0, 5, 5, 4, 4] 4 1 distinctSites_214 distinctSites_281 distinctSites_23 distinctSites_155 distinctSites_63 distinctSites_305 distinctSites_306 distinctSites_307 distinctSites_308 (by decide)

private theorem distinctSites_310 : tree distinctSites 5 1 [0, 0, 5, 0, 4] = 0 :=
  by decide

private theorem distinctSites_311 : tree distinctSites 4 2 [0, 4, 5, 0, 4] = 0 :=
  branch_distinctSites [0, 4, 5, 0, 4] 4 1 distinctSites_291 distinctSites_291 distinctSites_156 distinctSites_307 distinctSites_310 distinctSites_61 distinctSites_151 distinctSites_156 distinctSites_157 (by decide)

private theorem distinctSites_312 : tree distinctSites 5 1 [0, 4, 0, 5, 4] = 0 :=
  by decide

private theorem distinctSites_313 : tree distinctSites 5 1 [0, 4, 4, 5, 4] = 0 :=
  by decide

private theorem distinctSites_314 : tree distinctSites 4 2 [0, 4, 5, 5, 4] = 0 :=
  branch_distinctSites [0, 4, 5, 5, 4] 4 1 distinctSites_282 distinctSites_282 distinctSites_157 distinctSites_308 distinctSites_308 distinctSites_312 distinctSites_313 distinctSites_156 distinctSites_157 (by decide)

private theorem distinctSites_315 : tree distinctSites 3 3 [0, 4, 5, 4, 4] = 0 :=
  branch_distinctSites [0, 4, 5, 4, 4] 3 2 distinctSites_283 distinctSites_283 distinctSites_158 distinctSites_309 distinctSites_158 distinctSites_62 distinctSites_152 distinctSites_311 distinctSites_314 (by decide)

private theorem distinctSites_316 : tree distinctSites 3 3 [0, 4, 5, 0, 5] = 0 :=
  branch_distinctSites [0, 4, 5, 0, 5] 3 2 distinctSites_293 distinctSites_233 distinctSites_311 distinctSites_179 distinctSites_78 distinctSites_67 distinctSites_159 distinctSites_159 distinctSites_161 (by decide)

private theorem distinctSites_317 : tree distinctSites 4 2 [0, 4, 0, 5, 5] = 0 :=
  branch_distinctSites [0, 4, 0, 5, 5] 4 1 distinctSites_104 distinctSites_36 distinctSites_312 distinctSites_42 distinctSites_113 distinctSites_160 distinctSites_65 distinctSites_20 distinctSites_20 (by decide)

private theorem distinctSites_318 : tree distinctSites 3 3 [0, 4, 5, 5, 5] = 0 :=
  branch_distinctSites [0, 4, 5, 5, 5] 3 2 distinctSites_287 distinctSites_226 distinctSites_314 distinctSites_180 distinctSites_180 distinctSites_317 distinctSites_161 distinctSites_159 distinctSites_161 (by decide)

private theorem distinctSites_319 : tree distinctSites 2 4 [0, 4, 5, 4, 5] = 28 :=
  branch_distinctSites [0, 4, 5, 4, 5] 2 3 distinctSites_288 distinctSites_227 distinctSites_315 distinctSites_181 distinctSites_162 distinctSites_68 distinctSites_162 distinctSites_316 distinctSites_318 (by decide)

private theorem distinctSites_320 : tree distinctSites 2 4 [0, 4, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 4, 0, 0, 5] 2 3 distinctSites_294 distinctSites_234 distinctSites_303 distinctSites_81 distinctSites_81 distinctSites_163 distinctSites_316 distinctSites_163 distinctSites_163 (by decide)

private theorem distinctSites_321 : tree distinctSites 1 5 [0, 4, 0, 4, 5] = 74 :=
  branch_distinctSites [0, 4, 0, 4, 5] 1 4 distinctSites_295 distinctSites_235 distinctSites_304 distinctSites_82 distinctSites_164 distinctSites_164 distinctSites_319 distinctSites_320 distinctSites_320 (by decide)

private theorem distinctSites_322 : tree distinctSites 5 1 [0, 5, 0, 0, 0] = 0 :=
  by decide

private theorem distinctSites_323 : tree distinctSites 4 2 [0, 5, 0, 4, 0] = 0 :=
  branch_distinctSites [0, 5, 0, 4, 0] 4 1 distinctSites_195 distinctSites_165 distinctSites_74 distinctSites_3 distinctSites_14 distinctSites_165 distinctSites_165 distinctSites_322 distinctSites_322 (by decide)

private theorem distinctSites_324 : tree distinctSites 4 2 [0, 5, 5, 0, 0] = 0 :=
  branch_distinctSites [0, 5, 5, 0, 0] 4 1 distinctSites_205 distinctSites_166 distinctSites_75 distinctSites_166 distinctSites_71 distinctSites_322 distinctSites_322 distinctSites_166 distinctSites_167 (by decide)

private theorem distinctSites_325 : tree distinctSites 4 2 [0, 5, 5, 5, 0] = 0 :=
  branch_distinctSites [0, 5, 5, 5, 0] 4 1 distinctSites_196 distinctSites_167 distinctSites_76 distinctSites_167 distinctSites_167 distinctSites_200 distinctSites_200 distinctSites_166 distinctSites_167 (by decide)

private theorem distinctSites_326 : tree distinctSites 3 3 [0, 5, 5, 4, 0] = 0 :=
  branch_distinctSites [0, 5, 5, 4, 0] 3 2 distinctSites_197 distinctSites_168 distinctSites_77 distinctSites_168 distinctSites_172 distinctSites_323 distinctSites_323 distinctSites_324 distinctSites_325 (by decide)

private theorem distinctSites_327 : tree distinctSites 5 1 [4, 5, 5, 4, 0] = 0 :=
  by decide

private theorem distinctSites_328 : tree distinctSites 5 1 [4, 4, 5, 5, 0] = 0 :=
  by decide

private theorem distinctSites_329 : tree distinctSites 4 2 [4, 4, 5, 4, 0] = 0 :=
  branch_distinctSites [4, 4, 5, 4, 0] 4 1 distinctSites_169 distinctSites_70 distinctSites_140 distinctSites_327 distinctSites_169 distinctSites_123 distinctSites_48 distinctSites_169 distinctSites_328 (by decide)

private theorem distinctSites_330 : tree distinctSites 5 1 [4, 4, 5, 0, 0] = 0 :=
  by decide

private theorem distinctSites_331 : tree distinctSites 4 2 [0, 4, 5, 0, 0] = 0 :=
  branch_distinctSites [0, 4, 5, 0, 0] 4 1 distinctSites_330 distinctSites_170 distinctSites_156 distinctSites_166 distinctSites_71 distinctSites_49 distinctSites_49 distinctSites_170 distinctSites_171 (by decide)

private theorem distinctSites_332 : tree distinctSites 4 2 [0, 4, 5, 5, 0] = 0 :=
  branch_distinctSites [0, 4, 5, 5, 0] 4 1 distinctSites_328 distinctSites_171 distinctSites_157 distinctSites_167 distinctSites_167 distinctSites_190 distinctSites_190 distinctSites_170 distinctSites_171 (by decide)

private theorem distinctSites_333 : tree distinctSites 3 3 [0, 4, 5, 4, 0] = 0 :=
  branch_distinctSites [0, 4, 5, 4, 0] 3 2 distinctSites_329 distinctSites_172 distinctSites_158 distinctSites_168 distinctSites_172 distinctSites_50 distinctSites_50 distinctSites_331 distinctSites_332 (by decide)

private theorem distinctSites_334 : tree distinctSites 3 3 [0, 0, 5, 0, 0] = 0 :=
  branch_distinctSites [0, 0, 5, 0, 0] 3 2 distinctSites_173 distinctSites_173 distinctSites_173 distinctSites_324 distinctSites_173 distinctSites_51 distinctSites_51 distinctSites_173 distinctSites_174 (by decide)

private theorem distinctSites_335 : tree distinctSites 3 3 [0, 0, 5, 5, 0] = 0 :=
  branch_distinctSites [0, 0, 5, 5, 0] 3 2 distinctSites_174 distinctSites_174 distinctSites_174 distinctSites_325 distinctSites_325 distinctSites_201 distinctSites_201 distinctSites_173 distinctSites_174 (by decide)

private theorem distinctSites_336 : tree distinctSites 2 4 [0, 0, 5, 4, 0] = 0 :=
  branch_distinctSites [0, 0, 5, 4, 0] 2 3 distinctSites_175 distinctSites_175 distinctSites_175 distinctSites_326 distinctSites_333 distinctSites_52 distinctSites_52 distinctSites_334 distinctSites_335 (by decide)

private theorem distinctSites_337 : tree distinctSites 4 2 [5, 5, 0, 4, 5] = 0 :=
  branch_distinctSites [5, 5, 0, 4, 5] 4 1 distinctSites_176 distinctSites_176 distinctSites_176 distinctSites_2 distinctSites_9 distinctSites_39 distinctSites_39 distinctSites_43 distinctSites_115 (by decide)

private theorem distinctSites_338 : tree distinctSites 4 2 [0, 5, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 5, 0, 0, 5] 4 1 distinctSites_115 distinctSites_115 distinctSites_177 distinctSites_6 distinctSites_6 distinctSites_177 distinctSites_75 distinctSites_177 distinctSites_177 (by decide)

private theorem distinctSites_339 : tree distinctSites 3 3 [0, 5, 0, 4, 5] = 0 :=
  branch_distinctSites [0, 5, 0, 4, 5] 3 2 distinctSites_337 distinctSites_337 distinctSites_178 distinctSites_7 distinctSites_21 distinctSites_178 distinctSites_77 distinctSites_338 distinctSites_338 (by decide)

private theorem distinctSites_340 : tree distinctSites 3 3 [0, 5, 5, 0, 5] = 0 :=
  branch_distinctSites [0, 5, 5, 0, 5] 3 2 distinctSites_245 distinctSites_245 distinctSites_179 distinctSites_179 distinctSites_78 distinctSites_338 distinctSites_179 distinctSites_179 distinctSites_180 (by decide)

private theorem distinctSites_341 : tree distinctSites 3 3 [0, 5, 5, 5, 5] = 0 :=
  branch_distinctSites [0, 5, 5, 5, 5] 3 2 distinctSites_236 distinctSites_236 distinctSites_180 distinctSites_180 distinctSites_180 distinctSites_240 distinctSites_180 distinctSites_179 distinctSites_180 (by decide)

private theorem distinctSites_342 : tree distinctSites 2 4 [0, 5, 5, 4, 5] = 2 :=
  branch_distinctSites [0, 5, 5, 4, 5] 2 3 distinctSites_237 distinctSites_237 distinctSites_181 distinctSites_181 distinctSites_162 distinctSites_339 distinctSites_181 distinctSites_340 distinctSites_341 (by decide)

private theorem distinctSites_343 : tree distinctSites 2 4 [0, 0, 5, 0, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 0, 5] 2 3 distinctSites_182 distinctSites_246 distinctSites_334 distinctSites_340 distinctSites_182 distinctSites_81 distinctSites_182 distinctSites_182 distinctSites_183 (by decide)

private theorem distinctSites_344 : tree distinctSites 2 4 [0, 0, 5, 5, 5] = 0 :=
  branch_distinctSites [0, 0, 5, 5, 5] 2 3 distinctSites_183 distinctSites_238 distinctSites_335 distinctSites_341 distinctSites_341 distinctSites_241 distinctSites_183 distinctSites_182 distinctSites_183 (by decide)

private theorem distinctSites_345 : tree distinctSites 1 5 [0, 0, 5, 4, 5] = 36 :=
  branch_distinctSites [0, 0, 5, 4, 5] 1 4 distinctSites_184 distinctSites_239 distinctSites_336 distinctSites_342 distinctSites_319 distinctSites_82 distinctSites_184 distinctSites_343 distinctSites_344 (by decide)

private theorem distinctSites_346 : tree distinctSites 1 5 [0, 0, 0, 0, 5] = 0 :=
  branch_distinctSites [0, 0, 0, 0, 5] 1 4 distinctSites_185 distinctSites_247 distinctSites_259 distinctSites_185 distinctSites_185 distinctSites_185 distinctSites_343 distinctSites_185 distinctSites_185 (by decide)

private theorem distinctSites_347 : tree distinctSites 0 6 [0, 0, 0, 4, 5] = 138 :=
  branch_distinctSites [0, 0, 0, 4, 5] 0 5 distinctSites_186 distinctSites_248 distinctSites_260 distinctSites_186 distinctSites_321 distinctSites_186 distinctSites_345 distinctSites_346 distinctSites_346 (by decide)

private theorem total_distinctSites : amount distinctSites = 138 := by
  rw [amount,volume_eq (p:=distinctSites) (by decide)]
  exact distinctSites_347

private def words_distinctSites : List Tournament.Word := [
  [(1, 2), (2, 4), (0, 1), (1, 3)],
  [(1, 2), (0, 1), (2, 4), (1, 3)],
  [(1, 2), (0, 1), (1, 3), (2, 4)],
  [(1, 2), (2, 4), (0, 1), (1, 3), (0, 1)],
  [(1, 2), (0, 1), (2, 4), (1, 3), (0, 1)],
  [(1, 2), (0, 1), (1, 3), (2, 4), (0, 1)],
  [(1, 2), (2, 4), (0, 1), (1, 3), (0, 4)],
  [(1, 2), (0, 1), (2, 0), (1, 3), (0, 4)],
  [(1, 2), (0, 1), (2, 4), (1, 3), (0, 4)],
  [(1, 2), (0, 1), (1, 3), (2, 0), (0, 4)],
  [(1, 2), (0, 1), (1, 3), (2, 4), (0, 4)],
  [(1, 2), (2, 4), (0, 1), (1, 3), (1, 2)],
  [(1, 2), (0, 1), (2, 4), (1, 3), (1, 2)],
  [(1, 2), (0, 1), (1, 3), (2, 4), (1, 2)],
  [(1, 2), (2, 4), (0, 1), (0, 1), (1, 3)],
  [(1, 2), (2, 4), (1, 2), (0, 1), (1, 3)],
  [(1, 2), (2, 4), (1, 3), (0, 1), (1, 3)],
  [(1, 2), (2, 4), (2, 0), (0, 1), (1, 3)],
  [(1, 2), (0, 1), (2, 4), (0, 1), (1, 3)],
  [(1, 2), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(2, 4), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(3, 0), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(4, 1), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(1, 2), (1, 3), (2, 4), (0, 1), (1, 3)],
  [(1, 2), (2, 4), (2, 4), (0, 1), (1, 3)],
  [(1, 2), (3, 0), (2, 4), (0, 1), (1, 3)],
  [(1, 2), (2, 4), (3, 0), (0, 1), (1, 3)],
  [(1, 2), (2, 4), (0, 1), (0, 4), (1, 3)],
  [(1, 2), (0, 1), (2, 0), (0, 4), (1, 3)],
  [(1, 2), (0, 1), (2, 4), (0, 4), (1, 3)],
  [(1, 2), (2, 4), (0, 1), (1, 3), (1, 3)],
  [(1, 2), (0, 1), (2, 4), (1, 3), (1, 3)],
  [(1, 2), (2, 4), (0, 1), (2, 0), (1, 3)],
  [(1, 2), (0, 1), (2, 4), (2, 0), (1, 3)],
  [(1, 2), (0, 1), (0, 1), (2, 4), (1, 3)],
  [(1, 2), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(2, 4), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(3, 0), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(4, 1), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(1, 2), (1, 3), (0, 1), (2, 4), (1, 3)],
  [(1, 2), (2, 4), (0, 1), (2, 4), (1, 3)],
  [(1, 2), (3, 0), (0, 1), (2, 4), (1, 3)],
  [(1, 2), (0, 1), (0, 4), (2, 4), (1, 3)],
  [(1, 2), (0, 1), (1, 3), (2, 4), (1, 3)],
  [(1, 2), (0, 1), (2, 4), (2, 4), (1, 3)],
  [(1, 2), (2, 4), (0, 1), (1, 3), (2, 0)],
  [(1, 2), (0, 1), (2, 4), (1, 3), (2, 0)],
  [(1, 2), (0, 1), (1, 3), (2, 4), (2, 0)],
  [(1, 2), (0, 1), (1, 3), (0, 1), (2, 4)],
  [(1, 2), (0, 1), (1, 3), (0, 4), (2, 4)],
  [(1, 2), (0, 1), (1, 3), (1, 2), (2, 4)],
  [(1, 2), (0, 1), (0, 1), (1, 3), (2, 4)],
  [(1, 2), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(2, 4), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(3, 0), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(4, 1), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(1, 2), (1, 3), (0, 1), (1, 3), (2, 4)],
  [(1, 2), (2, 4), (0, 1), (1, 3), (2, 4)],
  [(1, 2), (3, 0), (0, 1), (1, 3), (2, 4)],
  [(1, 2), (0, 1), (0, 4), (1, 3), (2, 4)],
  [(1, 2), (0, 1), (1, 3), (1, 3), (2, 4)],
  [(1, 2), (0, 1), (2, 4), (1, 3), (2, 4)],
  [(1, 2), (0, 1), (1, 3), (2, 4), (2, 4)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3), (0, 1)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (1, 3), (0, 1)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 4), (0, 1)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3), (0, 4)],
  [(2, 0), (1, 2), (0, 1), (2, 0), (1, 3), (0, 4)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (1, 3), (0, 4)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 0), (0, 4)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 4), (0, 4)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3), (1, 2)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (1, 3), (1, 2)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 4), (1, 2)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (1, 2), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (1, 3), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (2, 0), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (2, 0), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(3, 0), (2, 0), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(3, 2), (2, 0), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(4, 1), (2, 0), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (2, 4), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (3, 0), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (4, 1), (1, 2), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (1, 3), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (3, 0), (2, 4), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (3, 0), (0, 1), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (0, 4), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (2, 0), (0, 4), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (0, 4), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (1, 3), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (2, 0), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (2, 0), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (2, 0), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(3, 0), (2, 0), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(3, 2), (2, 0), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(4, 1), (2, 0), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (2, 4), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (3, 0), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (4, 1), (1, 2), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (1, 3), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (3, 0), (0, 1), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (0, 4), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (2, 4), (1, 3)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3), (2, 0)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (1, 3), (2, 0)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 4), (2, 0)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (0, 1), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (0, 4), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (1, 2), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (2, 0), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(3, 0), (2, 0), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(3, 2), (2, 0), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(4, 1), (2, 0), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (2, 4), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (3, 0), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (4, 1), (1, 2), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (1, 3), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (2, 4), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (3, 0), (0, 1), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (0, 4), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (2, 4), (1, 3), (2, 4)],
  [(2, 0), (1, 2), (0, 1), (1, 3), (2, 4), (2, 4)]]

private theorem pair_distinctSites : TwoActions distinctSites :=
  effects words_distinctSites [3, 4, 3, 3, 4] [3, 4, 4, 3, 4] total_distinctSites rfl (by decide +kernel)

theorem censusProof : Tournament.Count.RouteCensus :=
  ⟨Tournament.Count.totals total_backToRoot total_sameSite total_distinctSites, pair_backToRoot, pair_sameSite, pair_distinctSites⟩
#print axioms censusProof
