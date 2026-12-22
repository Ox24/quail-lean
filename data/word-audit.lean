import Census.Receipt
open Census
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem submission0 : Optimal 2 1 1 1 [0, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission0

theorem submission1 : Optimal 2 1 1 1 [0, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission1

theorem submission2 : Optimal 3 1 1 1 [0, 1, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission2

theorem submission3 : Optimal 3 1 1 1 [0, 1, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission3

theorem submission4 : Optimal 3 2 1 1 [0, 2, 1, 0, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission4

theorem submission5 : Optimal 3 2 1 1 [0, 2, 1, 0, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission5

theorem submission6 : Optimal 3 2 1 2 [0, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission6

theorem submission7 : Optimal 3 2 1 2 [0, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission7

theorem submission8 : Optimal 3 2 2 1 [0, 2, 1, 0, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission8

theorem submission9 : Optimal 3 2 2 1 [1, 0, 2, 1, 0, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission9

theorem submission10 : Optimal 4 1 1 1 [0, 1, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission10

theorem submission11 : Optimal 4 1 1 1 [0, 1, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission11

theorem submission12 : Optimal 4 2 1 1 [0, 1, 3, 0, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission12

theorem submission13 : Optimal 4 2 1 1 [0, 1, 3, 2, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission13

theorem submission14 : Optimal 4 2 1 2 [0, 1, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission14

theorem submission15 : Optimal 4 2 1 2 [0, 1, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission15

theorem submission16 : Optimal 4 2 2 1 [0, 1, 3, 0, 2, 1, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission16

theorem submission17 : Optimal 4 2 2 1 [1, 0, 2, 1, 3, 2, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission17

theorem submission18 : Optimal 4 3 1 1 [0, 3, 2, 1, 0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission18

theorem submission19 : Optimal 4 3 1 1 [0, 3, 2, 1, 0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission19

theorem submission20 : Optimal 4 3 1 2 [0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission20

theorem submission21 : Optimal 4 3 1 2 [0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission21

theorem submission22 : Optimal 4 3 1 3 [0, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission22

theorem submission23 : Optimal 4 3 1 3 [0, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission23

theorem submission24 : Optimal 4 3 2 1 [0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission24

theorem submission25 : Optimal 4 3 2 1 [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission25

theorem submission26 : Optimal 4 3 3 1 [0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission26

theorem submission27 : Optimal 4 3 3 1 [2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission27

theorem submission28 : Optimal 5 1 1 1 [0, 1, 2, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission28

theorem submission29 : Optimal 5 1 1 1 [0, 1, 2, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission29

theorem submission30 : Optimal 5 2 1 1 [0, 1, 2, 4, 0, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission30

theorem submission31 : Optimal 5 2 1 1 [0, 1, 2, 4, 3, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission31

theorem submission32 : Optimal 5 2 1 2 [0, 1, 2, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission32

theorem submission33 : Optimal 5 2 1 2 [0, 1, 2, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission33

theorem submission34 : Optimal 5 2 2 1 [0, 1, 2, 4, 0, 1, 3, 2, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission34

theorem submission35 : Optimal 5 2 2 1 [1, 0, 2, 1, 3, 2, 4, 3, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission35

theorem submission36 : Optimal 5 3 1 1 [0, 1, 4, 0, 3, 2, 1, 4, 0, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission36

theorem submission37 : Optimal 5 3 1 1 [0, 1, 4, 3, 2, 0, 4, 3, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission37

theorem submission38 : Optimal 5 3 1 2 [0, 1, 4, 0, 3, 2, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission38

theorem submission39 : Optimal 5 3 1 2 [0, 1, 4, 3, 2, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission39

theorem submission40 : Optimal 5 3 1 3 [0, 1, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission40

theorem submission41 : Optimal 5 3 1 3 [0, 1, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission41

theorem submission42 : Optimal 5 3 2 1 [0, 1, 4, 0, 3, 2, 1, 4, 0, 3, 2, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission42

theorem submission43 : Optimal 5 3 2 1 [1, 0, 2, 1, 4, 3, 2, 0, 4, 3, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission43

theorem submission44 : Optimal 5 3 3 1 [0, 1, 4, 0, 3, 2, 1, 4, 0, 3, 2, 1, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission44

theorem submission45 : Optimal 5 3 3 1 [2, 1, 0, 3, 2, 1, 4, 3, 2, 0, 4, 3, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission45

theorem submission46 : Optimal 5 4 1 1 [0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission46

theorem submission47 : Optimal 5 4 1 1 [0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission47

theorem submission48 : Optimal 5 4 1 2 [0, 4, 3, 2, 1, 0, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission48

theorem submission49 : Optimal 5 4 1 2 [0, 4, 3, 2, 1, 0, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission49

theorem submission50 : Optimal 5 4 1 3 [0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission50

theorem submission51 : Optimal 5 4 1 3 [0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission51

theorem submission52 : Optimal 5 4 1 4 [0, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission52

theorem submission53 : Optimal 5 4 1 4 [0, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission53

theorem submission54 : Optimal 5 4 2 1 [0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission54

theorem submission55 : Optimal 5 4 2 1 [1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission55

theorem submission56 : Optimal 5 4 2 2 [0, 4, 3, 2, 1, 0, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission56

theorem submission57 : Optimal 5 4 2 2 [1, 0, 4, 3, 2, 1, 0, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission57

theorem submission58 : Optimal 5 4 3 1 [0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission58

theorem submission59 : Optimal 5 4 3 1 [2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission59

theorem submission60 : Optimal 5 4 4 1 [0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission60

theorem submission61 : Optimal 5 4 4 1 [3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission61

theorem submission62 : Optimal 6 1 1 1 [0, 1, 2, 3, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission62

theorem submission63 : Optimal 6 1 1 1 [0, 1, 2, 3, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission63

theorem submission64 : Optimal 6 2 1 1 [0, 1, 2, 3, 5, 0, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission64

theorem submission65 : Optimal 6 2 1 1 [0, 1, 2, 3, 5, 4, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission65

theorem submission66 : Optimal 6 2 1 2 [0, 1, 2, 3, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission66

theorem submission67 : Optimal 6 2 1 2 [0, 1, 2, 3, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission67

theorem submission68 : Optimal 6 2 2 1 [0, 1, 2, 3, 5, 0, 1, 2, 4, 3, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission68

theorem submission69 : Optimal 6 2 2 1 [1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission69

theorem submission70 : Optimal 6 3 1 1 [0, 1, 2, 5, 0, 1, 4, 3, 5, 0, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission70

theorem submission71 : Optimal 6 3 1 1 [0, 1, 2, 5, 4, 3, 0, 5, 4, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission71

theorem submission72 : Optimal 6 3 1 2 [0, 1, 2, 5, 0, 4, 3, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission72

theorem submission73 : Optimal 6 3 1 2 [0, 1, 2, 5, 4, 3, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission73

theorem submission74 : Optimal 6 3 1 3 [0, 1, 2, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission74

theorem submission75 : Optimal 6 3 1 3 [0, 1, 2, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission75

theorem submission76 : Optimal 6 3 2 1 [0, 1, 2, 5, 0, 1, 4, 3, 2, 5, 0, 4, 3, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission76

theorem submission77 : Optimal 6 3 2 1 [1, 0, 2, 1, 3, 2, 5, 4, 3, 0, 5, 4, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission77

theorem submission78 : Optimal 6 3 3 1 [0, 1, 2, 5, 0, 1, 4, 3, 2, 5, 0, 1, 4, 3, 2, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission78

theorem submission79 : Optimal 6 3 3 1 [2, 1, 0, 3, 2, 1, 4, 3, 2, 5, 4, 3, 0, 5, 4, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission79

theorem submission80 : Optimal 6 4 1 1 [0, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission80

theorem submission81 : Optimal 6 4 1 1 [0, 1, 5, 4, 3, 2, 0, 5, 4, 3, 1, 0, 5, 4, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission81

theorem submission82 : Optimal 6 4 1 2 [0, 1, 5, 0, 4, 3, 2, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission82

theorem submission83 : Optimal 6 4 1 2 [0, 1, 5, 4, 3, 2, 0, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission83

theorem submission84 : Optimal 6 4 1 3 [0, 1, 5, 0, 4, 3, 2, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission84

theorem submission85 : Optimal 6 4 1 3 [0, 1, 5, 4, 3, 2, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission85

theorem submission86 : Optimal 6 4 1 4 [0, 1, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission86

theorem submission87 : Optimal 6 4 1 4 [0, 1, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission87

theorem submission88 : Optimal 6 4 2 1 [0, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 3, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission88

theorem submission89 : Optimal 6 4 2 1 [1, 0, 2, 1, 5, 4, 3, 2, 0, 5, 4, 3, 1, 0, 5, 4, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission89

theorem submission90 : Optimal 6 4 2 2 [0, 1, 5, 0, 4, 3, 2, 1, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission90

theorem submission91 : Optimal 6 4 2 2 [1, 0, 2, 1, 5, 4, 3, 2, 0, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission91

theorem submission92 : Optimal 6 4 3 1 [0, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 3, 2, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission92

theorem submission93 : Optimal 6 4 3 1 [2, 1, 0, 3, 2, 1, 5, 4, 3, 2, 0, 5, 4, 3, 1, 0, 5, 4, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission93

theorem submission94 : Optimal 6 4 4 1 [0, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 3, 2, 1, 5, 0, 4, 3, 2, 1, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission94

theorem submission95 : Optimal 6 4 4 1 [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 0, 5, 4, 3, 1, 0, 5, 4, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission95

theorem submission96 : Optimal 6 5 1 1 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission96

theorem submission97 : Optimal 6 5 1 1 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission97

theorem submission98 : Optimal 6 5 1 2 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission98

theorem submission99 : Optimal 6 5 1 2 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission99

theorem submission100 : Optimal 6 5 1 3 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission100

theorem submission101 : Optimal 6 5 1 3 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission101

theorem submission102 : Optimal 6 5 1 4 [0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission102

theorem submission103 : Optimal 6 5 1 4 [0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission103

theorem submission104 : Optimal 6 5 1 5 [0, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission104

theorem submission105 : Optimal 6 5 1 5 [0, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission105

theorem submission106 : Optimal 6 5 2 1 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission106

theorem submission107 : Optimal 6 5 2 1 [1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission107

theorem submission108 : Optimal 6 5 2 2 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission108

theorem submission109 : Optimal 6 5 2 2 [1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission109

theorem submission110 : Optimal 6 5 3 1 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission110

theorem submission111 : Optimal 6 5 3 1 [2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission111

theorem submission112 : Optimal 6 5 4 1 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission112

theorem submission113 : Optimal 6 5 4 1 [3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission113

theorem submission114 : Optimal 6 5 5 1 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission114

theorem submission115 : Optimal 6 5 5 1 [4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission115

theorem submission116 : Optimal 7 1 1 1 [0, 1, 2, 3, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission116

theorem submission117 : Optimal 7 1 1 1 [0, 1, 2, 3, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission117

theorem submission118 : Optimal 7 2 1 1 [0, 1, 2, 3, 4, 6, 0, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission118

theorem submission119 : Optimal 7 2 1 1 [0, 1, 2, 3, 4, 6, 5, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission119

theorem submission120 : Optimal 7 2 1 2 [0, 1, 2, 3, 4, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission120

theorem submission121 : Optimal 7 2 1 2 [0, 1, 2, 3, 4, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission121

theorem submission122 : Optimal 7 2 2 1 [0, 1, 2, 3, 4, 6, 0, 1, 2, 3, 5, 4, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission122

theorem submission123 : Optimal 7 2 2 1 [1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 6, 5, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission123

theorem submission124 : Optimal 7 3 1 1 [0, 1, 2, 3, 6, 0, 1, 5, 4, 6, 0, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission124

theorem submission125 : Optimal 7 3 1 1 [0, 1, 2, 3, 6, 5, 4, 0, 6, 5, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission125

theorem submission126 : Optimal 7 3 1 2 [0, 1, 2, 3, 6, 0, 5, 4, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission126

theorem submission127 : Optimal 7 3 1 2 [0, 1, 2, 3, 6, 5, 4, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission127

theorem submission128 : Optimal 7 3 1 3 [0, 1, 2, 3, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission128

theorem submission129 : Optimal 7 3 1 3 [0, 1, 2, 3, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission129

theorem submission130 : Optimal 7 3 2 1 [0, 1, 2, 3, 6, 0, 1, 2, 5, 4, 3, 6, 0, 5, 4, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission130

theorem submission131 : Optimal 7 3 2 1 [1, 0, 2, 1, 3, 2, 4, 3, 6, 5, 4, 0, 6, 5, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission131

theorem submission132 : Optimal 7 3 3 1 [0, 1, 2, 3, 6, 0, 1, 2, 5, 4, 3, 6, 0, 1, 2, 5, 4, 3, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission132

theorem submission133 : Optimal 7 3 3 1 [2, 1, 0, 3, 2, 1, 4, 3, 2, 5, 4, 3, 6, 5, 4, 0, 6, 5, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission133

theorem submission134 : Optimal 7 4 1 1 [0, 1, 2, 6, 0, 1, 5, 4, 3, 2, 6, 0, 1, 5, 4, 6, 0, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission134

theorem submission135 : Optimal 7 4 1 1 [0, 1, 2, 6, 5, 4, 3, 0, 6, 5, 4, 1, 0, 6, 5, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission135

theorem submission136 : Optimal 7 4 1 2 [0, 1, 2, 6, 0, 5, 4, 3, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission136

theorem submission137 : Optimal 7 4 1 2 [0, 1, 2, 6, 5, 4, 3, 0, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission137

theorem submission138 : Optimal 7 4 1 3 [0, 1, 2, 6, 0, 5, 4, 3, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission138

theorem submission139 : Optimal 7 4 1 3 [0, 1, 2, 6, 5, 4, 3, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission139

theorem submission140 : Optimal 7 4 1 4 [0, 1, 2, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission140

theorem submission141 : Optimal 7 4 1 4 [0, 1, 2, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission141

theorem submission142 : Optimal 7 4 2 1 [0, 1, 2, 6, 0, 1, 5, 4, 3, 2, 6, 0, 1, 5, 4, 3, 6, 0, 5, 4, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission142

theorem submission143 : Optimal 7 4 2 1 [1, 0, 2, 1, 3, 2, 6, 5, 4, 3, 0, 6, 5, 4, 1, 0, 6, 5, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission143

theorem submission144 : Optimal 7 4 2 2 [0, 1, 2, 6, 0, 1, 5, 4, 3, 2, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission144

theorem submission145 : Optimal 7 4 2 2 [1, 0, 2, 1, 3, 2, 6, 5, 4, 3, 0, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission145

theorem submission146 : Optimal 7 4 3 1 [0, 1, 2, 6, 0, 1, 5, 4, 3, 2, 6, 0, 1, 5, 4, 3, 2, 6, 0, 5, 4, 3, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission146

theorem submission147 : Optimal 7 4 3 1 [2, 1, 0, 3, 2, 1, 4, 3, 2, 6, 5, 4, 3, 0, 6, 5, 4, 1, 0, 6, 5, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission147

theorem submission148 : Optimal 7 4 4 1 [0, 1, 2, 6, 0, 1, 5, 4, 3, 2, 6, 0, 1, 5, 4, 3, 2, 6, 0, 1, 5, 4, 3, 2, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission148

theorem submission149 : Optimal 7 4 4 1 [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3, 0, 6, 5, 4, 1, 0, 6, 5, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission149

theorem submission150 : Optimal 7 5 1 1 [0, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission150

theorem submission151 : Optimal 7 5 1 1 [0, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission151

theorem submission152 : Optimal 7 5 1 2 [0, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission152

theorem submission153 : Optimal 7 5 1 2 [0, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission153

theorem submission154 : Optimal 7 5 1 3 [0, 1, 6, 0, 5, 4, 3, 2, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission154

theorem submission155 : Optimal 7 5 1 3 [0, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission155

theorem submission156 : Optimal 7 5 1 4 [0, 1, 6, 0, 5, 4, 3, 2, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission156

theorem submission157 : Optimal 7 5 1 4 [0, 1, 6, 5, 4, 3, 2, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission157

theorem submission158 : Optimal 7 5 1 5 [0, 1, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission158

theorem submission159 : Optimal 7 5 1 5 [0, 1, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission159

theorem submission160 : Optimal 7 5 2 1 [0, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission160

theorem submission161 : Optimal 7 5 2 1 [1, 0, 2, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission161

theorem submission162 : Optimal 7 5 2 2 [0, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission162

theorem submission163 : Optimal 7 5 2 2 [1, 0, 2, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission163

theorem submission164 : Optimal 7 5 3 1 [0, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission164

theorem submission165 : Optimal 7 5 3 1 [2, 1, 0, 3, 2, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission165

theorem submission166 : Optimal 7 5 4 1 [0, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission166

theorem submission167 : Optimal 7 5 4 1 [3, 2, 1, 0, 4, 3, 2, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission167

theorem submission168 : Optimal 7 5 5 1 [0, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission168

theorem submission169 : Optimal 7 5 5 1 [4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission169

theorem submission170 : Optimal 7 6 1 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission170

theorem submission171 : Optimal 7 6 1 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission171

theorem submission172 : Optimal 7 6 1 2 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission172

theorem submission173 : Optimal 7 6 1 2 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission173

theorem submission174 : Optimal 7 6 1 3 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission174

theorem submission175 : Optimal 7 6 1 3 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission175

theorem submission176 : Optimal 7 6 1 4 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission176

theorem submission177 : Optimal 7 6 1 4 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission177

theorem submission178 : Optimal 7 6 1 5 [0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission178

theorem submission179 : Optimal 7 6 1 5 [0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission179

theorem submission180 : Optimal 7 6 1 6 [0, 6, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission180

theorem submission181 : Optimal 7 6 1 6 [0, 6, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission181

theorem submission182 : Optimal 7 6 2 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission182

theorem submission183 : Optimal 7 6 2 1 [1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission183

theorem submission184 : Optimal 7 6 2 2 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission184

theorem submission185 : Optimal 7 6 2 2 [1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission185

theorem submission186 : Optimal 7 6 2 3 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission186

theorem submission187 : Optimal 7 6 2 3 [1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission187

theorem submission188 : Optimal 7 6 3 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission188

theorem submission189 : Optimal 7 6 3 1 [2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission189

theorem submission190 : Optimal 7 6 3 2 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission190

theorem submission191 : Optimal 7 6 3 2 [2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission191

theorem submission192 : Optimal 7 6 4 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission192

theorem submission193 : Optimal 7 6 4 1 [3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission193

theorem submission194 : Optimal 7 6 5 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission194

theorem submission195 : Optimal 7 6 5 1 [4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission195

theorem submission196 : Optimal 7 6 6 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission196

theorem submission197 : Optimal 7 6 6 1 [5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission197

theorem submission198 : Optimal 2 1 1 1 [0, 1] :=
  verify_optimal (by decide) (by decide)
#print axioms submission198

theorem submission199 : Optimal 3 1 1 1 [0, 1, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission199

theorem submission200 : Optimal 3 2 1 1 [0, 2, 1, 0, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission200

theorem submission201 : Optimal 3 2 1 2 [1, 0, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission201

theorem submission202 : Optimal 3 2 2 1 [1, 0, 2, 1, 0, 2] :=
  verify_optimal (by decide) (by decide)
#print axioms submission202

theorem submission203 : Optimal 4 1 1 1 [0, 1, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission203

theorem submission204 : Valid 4 2 1 1 [0, 2, 3, 1, 0, 2, 3] :=
  (verify_word (by decide : feasible 4 2 1 1 [0, 2, 3, 1, 0, 2, 3] = true)).1
#print axioms submission204

theorem submission205 : Optimal 4 2 1 2 [1, 0, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission205

theorem submission206 : Optimal 4 2 2 1 [1, 0, 2, 3, 1, 0, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission206

theorem submission207 : Optimal 4 3 1 1 [0, 3, 2, 1, 0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission207

theorem submission208 : Optimal 4 3 1 2 [0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission208

theorem submission209 : Optimal 4 3 1 3 [2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission209

theorem submission210 : Optimal 4 3 2 1 [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission210

theorem submission211 : Optimal 4 3 3 1 [2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission211

theorem submission212 : Optimal 5 1 1 1 [0, 1, 2, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission212

theorem submission213 : Valid 5 2 1 1 [0, 2, 3, 4, 1, 0, 2, 3, 4] :=
  (verify_word (by decide : feasible 5 2 1 1 [0, 2, 3, 4, 1, 0, 2, 3, 4] = true)).1
#print axioms submission213

theorem submission214 : Optimal 5 2 1 2 [1, 0, 2, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission214

theorem submission215 : Optimal 5 2 2 1 [1, 0, 2, 3, 4, 1, 0, 2, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission215

theorem submission216 : Valid 5 3 1 1 [0, 3, 4, 2, 1, 0, 3, 4, 2, 1, 0, 3, 4] :=
  (verify_word (by decide : feasible 5 3 1 1 [0, 3, 4, 2, 1, 0, 3, 4, 2, 1, 0, 3, 4] = true)).1
#print axioms submission216

theorem submission217 : Valid 5 3 1 2 [0, 3, 4, 2, 1, 0, 3, 4] :=
  (verify_word (by decide : feasible 5 3 1 2 [0, 3, 4, 2, 1, 0, 3, 4] = true)).1
#print axioms submission217

theorem submission218 : Optimal 5 3 1 3 [2, 1, 0, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission218

theorem submission219 : Valid 5 3 2 1 [1, 0, 3, 4, 2, 1, 0, 3, 4, 2, 1, 0, 3, 4] :=
  (verify_word (by decide : feasible 5 3 2 1 [1, 0, 3, 4, 2, 1, 0, 3, 4, 2, 1, 0, 3, 4] = true)).1
#print axioms submission219

theorem submission220 : Optimal 5 3 3 1 [2, 1, 0, 3, 4, 2, 1, 0, 3, 4, 2, 1, 0, 3, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission220

theorem submission221 : Optimal 5 4 1 1 [0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission221

theorem submission222 : Optimal 5 4 1 2 [2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission222

theorem submission223 : Optimal 5 4 1 3 [0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission223

theorem submission224 : Optimal 5 4 1 4 [3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission224

theorem submission225 : Optimal 5 4 2 1 [1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission225

theorem submission226 : Optimal 5 4 2 2 [3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission226

theorem submission227 : Optimal 5 4 3 1 [2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission227

theorem submission228 : Optimal 5 4 4 1 [3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] :=
  verify_optimal (by decide) (by decide)
#print axioms submission228

theorem submission229 : Optimal 6 1 1 1 [0, 1, 2, 3, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission229

theorem submission230 : Valid 6 2 1 1 [0, 2, 3, 4, 5, 1, 0, 2, 3, 4, 5] :=
  (verify_word (by decide : feasible 6 2 1 1 [0, 2, 3, 4, 5, 1, 0, 2, 3, 4, 5] = true)).1
#print axioms submission230

theorem submission231 : Optimal 6 2 1 2 [1, 0, 2, 3, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission231

theorem submission232 : Optimal 6 2 2 1 [1, 0, 2, 3, 4, 5, 1, 0, 2, 3, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission232

theorem submission233 : Valid 6 3 1 1 [0, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5] :=
  (verify_word (by decide : feasible 6 3 1 1 [0, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5] = true)).1
#print axioms submission233

theorem submission234 : Valid 6 3 1 2 [0, 3, 4, 5, 2, 1, 0, 3, 4, 5] :=
  (verify_word (by decide : feasible 6 3 1 2 [0, 3, 4, 5, 2, 1, 0, 3, 4, 5] = true)).1
#print axioms submission234

theorem submission235 : Optimal 6 3 1 3 [2, 1, 0, 3, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission235

theorem submission236 : Valid 6 3 2 1 [1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5] :=
  (verify_word (by decide : feasible 6 3 2 1 [1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5] = true)).1
#print axioms submission236

theorem submission237 : Optimal 6 3 3 1 [2, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission237

theorem submission238 : Valid 6 4 1 1 [0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] :=
  (verify_word (by decide : feasible 6 4 1 1 [0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] = true)).1
#print axioms submission238

theorem submission239 : Valid 6 4 1 2 [2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] :=
  (verify_word (by decide : feasible 6 4 1 2 [2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] = true)).1
#print axioms submission239

theorem submission240 : Valid 6 4 1 3 [0, 4, 5, 3, 2, 1, 0, 4, 5] :=
  (verify_word (by decide : feasible 6 4 1 3 [0, 4, 5, 3, 2, 1, 0, 4, 5] = true)).1
#print axioms submission240

theorem submission241 : Optimal 6 4 1 4 [3, 2, 1, 0, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission241

theorem submission242 : Valid 6 4 2 1 [1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] :=
  (verify_word (by decide : feasible 6 4 2 1 [1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] = true)).1
#print axioms submission242

theorem submission243 : Optimal 6 4 2 2 [3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission243

theorem submission244 : Valid 6 4 3 1 [2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] :=
  (verify_word (by decide : feasible 6 4 3 1 [2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] = true)).1
#print axioms submission244

theorem submission245 : Optimal 6 4 4 1 [3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission245

theorem submission246 : Optimal 6 5 1 1 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission246

theorem submission247 : Optimal 6 5 1 2 [0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission247

theorem submission248 : Optimal 6 5 1 3 [2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission248

theorem submission249 : Optimal 6 5 1 4 [0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission249

theorem submission250 : Optimal 6 5 1 5 [4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission250

theorem submission251 : Optimal 6 5 2 1 [1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission251

theorem submission252 : Optimal 6 5 2 2 [1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission252

theorem submission253 : Optimal 6 5 3 1 [2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission253

theorem submission254 : Optimal 6 5 4 1 [3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission254

theorem submission255 : Optimal 6 5 5 1 [4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5] :=
  verify_optimal (by decide) (by decide)
#print axioms submission255

theorem submission256 : Optimal 7 1 1 1 [0, 1, 2, 3, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission256

theorem submission257 : Valid 7 2 1 1 [0, 2, 3, 4, 5, 6, 1, 0, 2, 3, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 2 1 1 [0, 2, 3, 4, 5, 6, 1, 0, 2, 3, 4, 5, 6] = true)).1
#print axioms submission257

theorem submission258 : Optimal 7 2 1 2 [1, 0, 2, 3, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission258

theorem submission259 : Optimal 7 2 2 1 [1, 0, 2, 3, 4, 5, 6, 1, 0, 2, 3, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission259

theorem submission260 : Valid 7 3 1 1 [0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 3 1 1 [0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6] = true)).1
#print axioms submission260

theorem submission261 : Valid 7 3 1 2 [0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 3 1 2 [0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6] = true)).1
#print axioms submission261

theorem submission262 : Optimal 7 3 1 3 [2, 1, 0, 3, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission262

theorem submission263 : Valid 7 3 2 1 [1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 3 2 1 [1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6] = true)).1
#print axioms submission263

theorem submission264 : Optimal 7 3 3 1 [2, 1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6, 2, 1, 0, 3, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission264

theorem submission265 : Valid 7 4 1 1 [0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 4 1 1 [0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] = true)).1
#print axioms submission265

theorem submission266 : Valid 7 4 1 2 [2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 4 1 2 [2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] = true)).1
#print axioms submission266

theorem submission267 : Valid 7 4 1 3 [0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 4 1 3 [0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] = true)).1
#print axioms submission267

theorem submission268 : Optimal 7 4 1 4 [3, 2, 1, 0, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission268

theorem submission269 : Valid 7 4 2 1 [1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 4 2 1 [1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] = true)).1
#print axioms submission269

theorem submission270 : Optimal 7 4 2 2 [3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission270

theorem submission271 : Valid 7 4 3 1 [2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] :=
  (verify_word (by decide : feasible 7 4 3 1 [2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] = true)).1
#print axioms submission271

theorem submission272 : Optimal 7 4 4 1 [3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6, 3, 2, 1, 0, 4, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission272

theorem submission273 : Valid 7 5 1 1 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 1 1 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission273

theorem submission274 : Valid 7 5 1 2 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 1 2 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission274

theorem submission275 : Valid 7 5 1 3 [2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 1 3 [2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission275

theorem submission276 : Valid 7 5 1 4 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 1 4 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission276

theorem submission277 : Optimal 7 5 1 5 [4, 3, 2, 1, 0, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission277

theorem submission278 : Valid 7 5 2 1 [1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 2 1 [1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission278

theorem submission279 : Valid 7 5 2 2 [1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 2 2 [1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission279

theorem submission280 : Valid 7 5 3 1 [2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 3 1 [2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission280

theorem submission281 : Valid 7 5 4 1 [3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 4 1 [3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission281

theorem submission282 : Optimal 7 5 5 1 [4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission282

theorem submission283 : Optimal 7 6 1 1 [0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission283

theorem submission284 : Optimal 7 6 1 2 [3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission284

theorem submission285 : Optimal 7 6 1 3 [4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission285

theorem submission286 : Optimal 7 6 1 4 [2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission286

theorem submission287 : Optimal 7 6 1 5 [0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission287

theorem submission288 : Optimal 7 6 1 6 [5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission288

theorem submission289 : Optimal 7 6 2 1 [1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission289

theorem submission290 : Optimal 7 6 2 2 [4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission290

theorem submission291 : Optimal 7 6 2 3 [5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission291

theorem submission292 : Optimal 7 6 3 1 [2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission292

theorem submission293 : Optimal 7 6 3 2 [5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission293

theorem submission294 : Optimal 7 6 4 1 [3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission294

theorem submission295 : Optimal 7 6 5 1 [4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission295

theorem submission296 : Optimal 7 6 6 1 [5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission296

theorem submission297 : Optimal 7 5 1 2 [0, 1, 6, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 0, 6] :=
  verify_optimal (by decide) (by decide)
#print axioms submission297

theorem submission298 : Valid 7 5 1 2 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] :=
  (verify_word (by decide : feasible 7 5 1 2 [0, 5, 6, 4, 3, 2, 1, 0, 5, 6, 4, 3, 2, 1, 0, 5, 6] = true)).1
#print axioms submission298

theorem submission299 : Optimal 4 2 1 1 [0, 1, 3, 0, 2, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission299

theorem submission300 : Optimal 4 2 1 1 [0, 1, 3, 2, 0, 3] :=
  verify_optimal (by decide) (by decide)
#print axioms submission300

theorem submission301 : Valid 4 2 1 1 [0, 2, 3, 1, 0, 2, 3] :=
  (verify_word (by decide : feasible 4 2 1 1 [0, 2, 3, 1, 0, 2, 3] = true)).1
#print axioms submission301
