module

public import J2.ThreeNinetyOne.Eleven.ShortTranslate

/-! # Transferring a vanishing translated difference to the first band -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Window

def changeAt (v : K) (h : K[X]) (i : ℕ) := rear v h i - h.coeff 7*front v h i

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
  (hb : Bands O (Good.dilate v⁻¹ w) β) (hs : Red O (d*7) 0)
include pr sol hb hs

theorem translate (hi : i < 7) :
    Red O (d*(rear v h i-front v h i - (w.coeff 7+l.coeff 7-1)*front v w i)) 0 := by
  rw [difference pr.stage.roots.product hi]
  have hh := (left pr sol hb hs hi).add (right pr sol hs hi)
  rw [add_zero] at hh
  convert hh using 1
  ring

theorem compare (hi : i < 7) :
    Red O (d*(rear v h i-front v h i - (h.coeff 7-1)*front v w i)) 0 := by
  have ht := pr.stage.roots
  have hm := translate pr sol hb hs (by decide : 0 < 7)
  simp only [rear,front,coeff_dilate,pow_zero,mul_one,one_mul,add_zero,ht.w0,pr.stage.source.sys.one] at hm
  have hq := (translate pr sol hb hs hi).sub (hm.mul (ht.large.coeff i))
  rw [zero_mul,zero_sub,neg_zero] at hq
  convert hq using 1
  unfold front
  ring

omit hs in
theorem rear_mem (hi : i < 7) : rear v h i ∈ O := by
  have ht := pr.stage.roots
  have h₇ : Red O ((1:K)*7) 0 := by
    simpa [show (7:ResidueField O)=0 from CharP.cast_eq_zero _ 7] using Red.ofNat O 7
  have hh := compare pr sol hb h₇ hi
  rw [one_mul] at hh
  have hu := (hh.add (((at_seven pr sol).sub (Red.one O)).mul (ht.large.coeff i))).add
    (front_red pr sol hb hi)
  simp only [front,sub_add_cancel] at hu
  exact hu.mem

theorem transfer (hi : i < 7) (hz : Red O (d*changeAt v h i) 0) :
    Red O (d*(front v h i - band β i)) 0 := by
  have ht := pr.stage.roots
  have hc := compare pr sol hb hs hi
  have hq := hc.sub hz
  rw [sub_self] at hq
  have he : Red O (d*(front v h i-front v w i)) 0 := by
    apply hq.solve ((at_seven pr sol).sub (Red.one O)) (by norm_num) _ (mul_zero _)
    unfold changeAt
    ring
  have hu := he.add ((hb.first (by simp [coeff_dilate,ht.w0]) hi).scale hs)
  rwa [add_zero,← mul_add,sub_add_sub_cancel] at hu

end Window

end Short

end J2.ThreeNinetyOne.Eleven
