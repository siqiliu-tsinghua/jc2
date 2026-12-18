module

public import J2.Orbit360.Far

/-! # Inner masses are Lagrange coefficients on the reduced fibre -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

def bary {ι : Type*} (V : Finset ι) (Y : ι → K) (i : ι) :=
  ∏ j ∈ V.erase i, Y j/(Y j-Y i)

def position (y : K → O) (q : ResidueField O) (i : K) := (red y i-red y 0)/q

theorem Nest.within (h : Nest f u S T x y t a d c) (hi : i ∈ T) (hj : j ∈ T)
    (hn : j ≠ i) (hq : q ≠ 0) :
    Red O (j/(j-i)) (position y q j/(position y q j-position y q i)) := by
  have hb : residue O (y j-y i) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    exact fun he => hn (h.close.distinct hj hi he)
  have he := quotient_red (y j-y 0) _ hb
  rw [map_sub,map_sub] at he
  have ht := mul_ne_zero h.width (subtype_ne h.close.ne)
  rw [show j/(j-i) = O.subtype (y j-y 0)/O.subtype (y j-y i) by
    conv_lhs => lhs; rw [h.single hj]
    rw [h.diff hj hi,mul_div_mul_left _ _ ht]]
  rw [position,position,← sub_div,sub_sub_sub_cancel_right,div_div_div_cancel_right₀ hq]
  exact he

theorem Nest.across (h : Nest f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∈ T)
    (hj : j ∈ u) (hj' : j ∉ T) : Red O (j/(j-i)) 1 := by
  rw [h.fibre] at hi'
  have he := (mem_fibre.mp hi').2
  have hd : residue O (x j-x i) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    exact fun hh => h.other (h.root hj) hj' (hh.trans he)
  have hx : residue O (x j-x 0) = residue O (x j-x i) := by rw [map_sub,map_sub]; exact congrArg (_-·) he.symm
  rw [h.cross hj hi]
  have hr := quotient_red (x j-x 0) _ hd
  rwa [hx,div_self hd] at hr

theorem Nest.near (h : Nest f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∈ T)
    (hq : q ≠ 0) : Red O (mass u i) (bary (u ∩ T) (position y q) i) := by
  have ht : (u ∩ T).erase i = u.erase i ∩ T := by ext; simp
  rw [mass,bary,ht,← Finset.prod_ite_mem]
  refine prod_red fun j hj => ?_
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  split
  · rename_i hh; exact h.within hi' hh hn hq
  rename_i hh; exact h.across hi hi' hj hh

theorem Nest.inverse (h : Nest f u S T x y t a d c) (hi : i ∈ u) (s : O) :
    Red O (t*O.subtype d*O.subtype s/i)
      (if i ∈ T then (position y (residue O s) i)⁻¹ else 0) := by
  rw [position,inv_div]
  exact h.radii hi _

theorem reduce_factors {R : K → K} {B : K → ResidueField O}
    (hr : ∀ i ∈ u, Red O (R i) (B i)) :
    RedPoly O (factors u R) (factors u B) := by
  unfold factors
  induction u using Finset.induction_on with
  | empty => simpa using RedPoly.one O
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact ((RedPoly.one O).sub ((hr i (Finset.mem_insert_self ..)).const.mul (RedPoly.var _))).mul
      (ih fun j hj => hr _ (Finset.mem_insert_of_mem hj))

theorem Nest.polynomial (h : Nest f u S T x y t a d c) (s : O) :
    RedPoly O (factors u (t*O.subtype d*O.subtype s/·))
      (factors (u ∩ T) fun i => (position y (residue O s) i)⁻¹) := by
  have hb := reduce_factors (fun i hi => h.inverse (i := i) hi s : ∀ i ∈ u, _)
  unfold factors at hb ⊢
  rw [← Finset.prod_ite_mem]
  convert hb using 1
  exact Finset.prod_congr rfl fun i _ => by by_cases ht : i ∈ T <;> simp [ht]

end J2.Orbit360
