module

public import J2.Twenty345.Reverse.Branch
public import J2.Residue.Paired
public import J2.Residue.DivideDir

/-! # Two opposite centers at the end of the exterior expansion -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}

structure Bud (K : Type*) where
  d : K
  b : K
  e : K
  s : K
  g : K

namespace Bud
variable (o : Bud K)

def other := Bud.mk (-o.d) o.b (-o.e) o.s (-o.g)

open MvPolynomial renaming C → mc in
def row : Plane K :=
  mc o.d+mc o.b*x K+mc o.e*x K^2+mc o.s*x K^3+mc o.g*x K^4

def push := subst (x K) (y K+o.row)
def endAt := subst (x K) (x K^5*y K+o.row)

omit [CharZero K] [IsAlgClosed K] in
theorem end_eq (U : Plane K) : zoom 5 1 (o.push U) = o.endAt U := by
  simp [zoom,push,endAt,subst_subst,row]

omit [CharZero K] [IsAlgClosed K] in
theorem reflected (U : Plane K) :
    subst (-x K) (y K) (o.endAt U) = o.other.endAt (Residue.mirror U) := by
  simp only [Residue.mirror,endAt,subst_subst,map_add,map_mul,map_pow,subst_y,subst_x,
    map_neg,row,other,subst_C]
  congr 2
  ring

end Bud

structure Pair (U : Plane K) (o : Bud K) : Prop where
  nz : o.d ≠ 0
  factors : border U = (X-C o.d)^20*(X-C (-o.d))^20
  first : x K^100 ∣ o.endAt U
  second : x K^100 ∣ o.other.endAt U

namespace Window
variable (g : Window P Q R f J 3)
include g

omit [CharZero K] [IsAlgClosed K] in
theorem symmetric : Residue.mirror (exterior P) = exterior P := by
  obtain ⟨hw,he⟩ := Residue.tilt g.table.first g.level (b := 2) (a := 3) (u := 9) (by decide)
  change reindex _ _ 1 _ = exterior P at he
  rw [← he]
  exact mirror_even hw (by decide) (by decide) (by decide)

omit [IsAlgClosed K] in
theorem factors (hz : z ≠ 0) (ho : (border (exterior P)).rootMultiplicity z = 20) :
    border (exterior P) = (X-C z)^20*(X-C (-z))^20 := by
  have hm : MonicY (exterior P) 40 :=
    g.table.monic.dir_invert g.level (by decide : (0:ℤ) < 2)
  have hB : (border (exterior P)).comp (-X) = border (exterior P) := by
    rw [← mirror_border,g.symmetric]
  have hd := pow_rootMultiplicity_dvd (border (exterior P)) z
  rw [ho] at hd
  have hd' : (X-C (-z))^20 ∣ border (exterior P) := by
    obtain ⟨L,hL⟩ := hd
    exact ⟨C ((-1:K)^20)*L.comp (-X),by rw [← hB,hL,mul_comp,mirror_power]; ring⟩
  have hcop : IsCoprime ((X-C z)^20) ((X-C (-z))^20) := by
    apply IsCoprime.pow
    apply coprime_linear
    rw [eval_sub,eval_X,eval_C,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero (by norm_num) hz
  have h₁ := (monic_X_sub_C z).pow 20
  have h₂ := (monic_X_sub_C (-z)).pow 20
  exact (eq_of_monic_of_dvd_of_natDegree_le (h₁.mul h₂) hm.border_monic
    (hcop.mul_dvd hd hd') (by rw [hm.border_degree,h₁.natDegree_mul h₂];simp))

theorem pair : ∃ o, Pair (exterior P) o := by
  obtain ⟨z,hn,hz⟩ := g.root
  have hp : Bound (dir 2 3) P (40*(3:ℤ)) := g.level
  have ho : (border (exterior P)).rootMultiplicity z = 20 := by
    rw [exterior,hp.border_reindex];exact hz
  obtain ⟨B,h,he⟩ := g.branch ho
  obtain ⟨p,hd,hz',ht⟩ := h.follow he
  let o := Bud.mk z (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)
  have hx : along p = o.row := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hd]
    simp [Finset.sum_range_succ,coeff_zero_eq_eval_zero,hz',o,Bud.row]
  rw [hx] at ht
  refine ⟨o,hn,g.factors hn ho,ht,?_⟩
  have hh := map_dvd (subst (-x K) (y K)) (show x K^100 ∣ o.endAt (exterior P) from ht)
  rw [map_pow,Bud.reflected,g.symmetric,subst_x,
    Even.neg_pow (by decide : Even 100)] at hh
  exact hh

end Window

end J2.Twenty345.Reverse
