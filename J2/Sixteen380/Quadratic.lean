module

public import J2.Sixteen380.Frobenius

/-! # A quadratic representative for the eleventh-root amplitude -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial

namespace Orbit
variable {K : Type*} [Field K] [CharP K 157] {a b c x : K}

def ampR (x : K) := 52*x^2 + 69*x + 18
def deriv (x : K) := 3*x^2 + 2*x + 86

theorem Root.ne (h : Root x) : x ≠ 0 := by
  rintro rfl
  norm_num [Root] at h
  rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 157] at h
  revert h
  decide

set_option maxHeartbeats 3000000 in
theorem Root.power (h : Root x) : ampR x^11 * deriv x^13 = x^20 := by
  have hp : (157:K) = 0 := by simpa using CharP.cast_eq_zero K 157
  unfold Root at h
  unfold ampR deriv
  linear_combination (-9*x^45
    + 14*x^44 - 59*x^43 - 48*x^42
    + 20*x^41 + 38*x^40 + 72*x^39
    - 56*x^38 + 24*x^37 - 53*x^36
    - 20*x^35 + 40*x^34 - 72*x^33
    - 41*x^32 + 24*x^31 - 10*x^30
    - 47*x^29 - 30*x^28 - 50*x^27
    + 7*x^26 - 73*x^25 - 31*x^24
    + 22*x^23 + 44*x^22 + 38*x^21
    + 53*x^20 - 67*x^19 - 35*x^18
    + 44*x^17 + 3*x^16 + 34*x^15
    - 55*x^14 + 73*x^13 + 50*x^12
    + 50*x^11 + 29*x^10 + 57*x^9
    - 26*x^8 + 3*x^7 + 60*x^6
    - 73*x^5 + 19*x^4 - 38*x^3
    - 41*x^2 - 75*x - 19) * h + (76333194709967891510109*x^48
    + 1775725407708163322372983*x^47 + 48431953507333102875296271*x^46 + 787749045350845635144396196*x^45
    + 12673725908705325443717575336*x^44 + 159728517458068509098786853249*x^43 + 1911064600364088314751037493970*x^42
    + 19675717220946272286428631873192*x^41 + 190111596061236520898408060690554*x^40 + 1648857217563229808836384925106009*x^39
    + 13385909856754565113001240252424617*x^38 + 99661859873258952886848009804420389*x^37 + 694620673691711533563224166621866881*x^36
    + 4491134114657108472920192067859994991*x^35 + 27199917404523691334220741464933268401*x^34 + 153721034650975106958782937921751416416*x^33
    + 813927796967248790136336919805008449390*x^32 + 4031185664126925906057554650868722851381*x^31 + 18692191229601583076045753320482913155260*x^30
    + 81059713899483342942153414246670020516050*x^29 + 328455892199556319723757794812851626460884*x^28 + 1241723105774735996934649932736572941756968*x^27
    + 4370435563033896628398814342516902356581004*x^26 + 14284871222426971163902457438320785021221961*x^25 + 43216155066933659864895520390770091621871609*x^24
    + 120530435656200357275527844371054484141652187*x^23 + 308417425178559890719142078606352327396311174*x^22 + 719837431487334368534088291854243288017944706*x^21
    + 1521923664278893032369785774100311452068909003*x^20 + 2891600309536988398820573444728241283785167258*x^19 + 4892075672005280409779387206613776636928215034*x^18
    + 7297806640039550123766467125707871244939774627*x^17 + 9508316049639332214460009496464282037003423359*x^16 + 10730168433241438574617215695097335076453390393*x^15
    + 10417051862223914690709402826602307181857762445*x^14 + 8652657107083236968761388443143410690120061032*x^13 + 6121067202202690786916183667553860812364866900*x^12
    + 3671989708166619054319589370287187461892375069*x^11 + 1859313125814218698287962621977086484884830128*x^10 + 790241924727760283163750060204658908350552176*x^9
    + 279917571389813681668873754047105335842357777*x^8 + 81858929943153843748060085742034917339439227*x^7 + 19512643809483680682696128149744754051120337*x^6
    + 3724601247106810025264796655019901708441106*x^5 + 555047661428737366872793665995231848267165*x^4 + 62157416922663736013408141731911543986538*x^3
    + 4916281468529857630487678980018150418474*x^2 + 244708877890407108176216863722850192061*x + 5762059915645252706896408765218157307) * hp

theorem Root.square (h : Root x) : ampR x^2 = 64 + 59*x + 93*x^2 := by
  have hp : (157:K) = 0 := by simpa using CharP.cast_eq_zero K 157
  unfold Root at h
  unfold ampR
  linear_combination (35*x + 76) * h + (17*x^4 + 45*x^3
    + 22*x^2 - 38*x - 24) * hp

theorem Root.nonzero (h : Root x) : ampR x ≠ 0 ∧ deriv x ≠ 0 := by
  have he := h.power.trans_ne (pow_ne_zero 20 h.ne)
  constructor <;> intro hz <;> simp [hz] at he

structure Triple (a b c : K) : Prop where
  sum : a+b+c = -1
  pair : a*b+a*c+b*c = 86
  prod : a*b*c = -53

namespace Triple
variable (h : Triple a b c)
include h

omit [CharP K 157] in
theorem rotate : Triple b c a := by
  constructor
  · linear_combination h.sum
  · linear_combination h.pair
  · linear_combination h.prod

omit [CharP K 157] in
theorem root : Root a := by
  unfold Root
  linear_combination a^2*h.sum - a*h.pair + h.prod

omit [CharP K 157] in
theorem diff : deriv a = (a-b)*(a-c) := by
  unfold deriv
  linear_combination 2*a*h.sum - h.pair

omit [CharP K 157] in
theorem locate (hx : Root x) : x = a ∨ x = b ∨ x = c := by
  have he : (x-a)*(x-b)*(x-c) = 0 := by
    unfold Root at hx
    linear_combination hx - x^2*h.sum + x*h.pair - h.prod
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using he

theorem cycle :
    (σ K a = b ∧ σ K b = c ∧ σ K c = a) ∨
    (σ K a = c ∧ σ K b = a ∧ σ K c = b) := by
  have hf {x : K} (hx : Root x) : Root (σ K x) := by
    unfold Root at *
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero] using congrArg (σ K) hx
  have ha := h.root
  have hb := h.rotate.root
  have hc := h.rotate.rotate.root
  have hs := h.locate (hf ha)
  have ht := h.locate (hf hb)
  have hu := h.locate (hf hc)
  have hi := (σ K).injective
  have hn := move ha
  have hm := move hb
  have hl := move hc
  have hij : a ≠ b ∧ a ≠ c := by
    have hh := ha.nonzero.2
    rw [h.diff,mul_ne_zero_iff,sub_ne_zero,sub_ne_zero] at hh
    exact hh
  have hj : b ≠ c := by
    have hh := hb.nonzero.2
    rw [h.rotate.diff,mul_ne_zero_iff,sub_ne_zero] at hh
    exact hh.1
  have hi₁ := mt (@hi a b) hij.1
  have hi₂ := mt (@hi a c) hij.2
  have hi₃ := mt (@hi b c) hj
  grind

theorem nondegenerate : ampR a + ampR b + ampR c ≠ 0 ∧
    ampR a^2 + ampR b^2 + ampR c^2 - (ampR a*ampR b + ampR a*ampR c + ampR b*ampR c) ≠ 0 := by
  have hs : a^2+b^2+c^2 = -171 := by
    linear_combination (a+b+c-1)*h.sum - 2*h.pair
  have ht : ampR a + ampR b + ampR c = -8907 := by
    unfold ampR
    linear_combination 52*hs + 69*h.sum
  have hu : ampR a^2 + ampR b^2 + ampR c^2 = -15770 := by
    rw [h.root.square,h.rotate.root.square,h.rotate.rotate.root.square]
    linear_combination 93*hs + 59*h.sum
  constructor
  · rw [ht,neg_ne_zero,← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 157]
    decide
  intro hd
  have hi : (79381959 : K) = 0 := by
    linear_combination -2*hd + 3*hu - (ampR a + ampR b + ampR c - 8907)*ht
  rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 157] at hi
  revert hi
  decide +kernel

end Triple
end Orbit

end J2.Sixteen380
