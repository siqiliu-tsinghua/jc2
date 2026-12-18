module

public import J2.Sixteen380.Clock
public import J2.Check.Horner

/-! # The degree-fifteen polynomial for the normalized cubic -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial

open Check
variable {K : Type*} [Field K] [CharZero K] {x y z : K}

theorem unit_linear (ha : ninth x y z = 0) (hb : tenth x y z = 0)
    (hz : z ≠ 0) : x ≠ 0 := by
  rintro rfl
  unfold ninth at ha
  unfold tenth at hb
  have he : 9883*y^3-31552*z^2 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination -ha/24
  have hy : y ≠ 0 := by
    intro h
    rw [h] at he
    apply pow_ne_zero 2 hz
    linear_combination -he/31552
  have hf : 34307*y^3-813888*z^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hy)
    linear_combination hb/37
  apply pow_ne_zero 2 hz
  linear_combination (34307*he-9883*hf)/(9883*813888-34307*31552)

omit [CharZero K] in
theorem rescale (ha : ninth x y z = 0) (hb : tenth x y z = 0) (hx : x ≠ 0) :
    ninth 1 (y/x^2) (z/x^3) = 0 ∧ tenth 1 (y/x^2) (z/x^3) = 0 := by
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 9 hx)
    unfold ninth at *
    field_simp
    linear_combination ha
  apply mul_left_cancel₀ (pow_ne_zero 10 hx)
  unfold tenth at *
  field_simp
  linear_combination hb

def phi : List ℤ := [-256901120,12485394432,-285198778368,4069570641920,-40630806773760,301028900143104,-1711440373164032,7609229537538048,-26693893529736384,73936436512676416,-160472429635250208,268203658104043200,-334396738052099212,293893294771212612,-162992706315683829,43063541073052864]
def offset : List ℤ := [245274624,-6729096192,83661694144,-617574279840,2950880451680,-9318315617744,18928028785722,-22547092172179,12024976611681]
def factor : List ℤ := [3722453504,-76923556864,766868966976,-4634037284800,17972889620000,-43850120713056,61378554585096,-37623375129024]

set_option maxHeartbeats 1500000 in
theorem eliminated (ha : ninth 1 y z = 0) (hb : tenth 1 y z = 0) :
    Horner.val y phi = 0 ∧ Horner.val y factor*z+Horner.val y offset = 0 := by
  unfold ninth at ha
  unfold tenth at hb
  constructor
  · norm_num [Horner.val,phi]
    refine mul_left_cancel₀ (show (-3556995:K) ≠ 0 by norm_num) ?_
    linear_combination (-10328351359341720135*y^10 + 17702889076084533696*y^9*z
      + 26663620821200726682*y^9 - 51632653029070158432*y^8*z
      - 30407569463076232227*y^8 + 17234816666104346112*y^7*z^2
      + 59553202681348494096*y^7*z + 20517583435514811522*y^7
      - 28116779312777456448*y^6*z^2 - 37854056845328785488*y^6*z
      - 9216337072144931792*y^6 + 20087214097202396928*y^5*z^2
      + 15077151519249146208*y^5*z + 2926059549631293488*y^5
      - 8233165060246560000*y^4*z^2 - 3992097750692897664*y^4*z
      - 675040463702055584*y^4 + 2122796871719462400*y^3*z^2
      + 716637091522954560*y^3*z + 113071943325326272*y^3
      - 351293471344101888*y^2*z^2 - 85303065252437760*y^2*z
      - 13264145021430016*y^2 + 35237758316716032*y*z^2 + 6142869893368320*y*z
      + 988582096208896*y - 1705211280740352*z^2 - 198765301905408*z
      - 35856616513536)*ha +
      (-120672560149763520*y^10 + 368860109875636080*y^9 - 390354598432183176*y^8*z
      - 465855182660114862*y^8 + 445159774526611968*y^7*z^2
      + 668413766282193408*y^7*z + 336563350160315967*y^7
      - 726231057850855872*y^6*z^2 - 504917356966425144*y^6*z
      - 158724105483365310*y^6 + 518834628276878592*y^5*z^2
      + 221407950536884608*y^5*z + 52255186349599016*y^5
      - 212655229983840000*y^4*z^2 - 62339506957455840*y^4*z
      - 12400793369572496*y^4 + 54829929153753600*y^3*z^2
      + 11709964744945152*y^3*z + 2125564335155744*y^3
      - 9073593617260032*y^2*z^2 - 1449577880256576*y^2*z - 254318610634816*y^2
      + 910159524814848*y*z^2 + 108542491749888*y*z + 19295971770880*y
      - 44044069859328*z^2 - 3653151269376*z - 712431827968)*hb
  · norm_num [Horner.val,factor,offset]
    refine mul_left_cancel₀ (show (5365:K) ≠ 0 by norm_num) ?_
    linear_combination (983324208483*y^4 - 1382245778196*y^3 + 957324670776*y^2*z + 507057372211*y^2
      - 413112003984*y*z - 47003352343*y + 31334593464*z - 869877308)*ha +
      (-13781960928*y^3 + 24726833064*y^2*z + 6704599171*y^2 - 10670310576*y*z
      - 496574953*y + 809344296*z - 49678589)*hb

end J2.Sixteen380
