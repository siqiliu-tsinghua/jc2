module

public import J2.OneTwentySix.Input
public import J2.Cover.Full
public import J2.Residue.Shifts

/-! # Light and heavy coordinates for the column of ratio five to eight -/

@[expose] public section
noncomputable section
namespace J2.FiveEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R U V G H : Plane K} {z J v : K}
    {f g A B : K[X]} {p q i j m n k d N : ℕ}

open scoped Classical

/-- The double root stays at zero in these coordinates. Its support
bounds are inherited from the two original polynomials. -/
structure Mother (P Q R : Plane K) (f : K[X]) (J z : K) : Prop extends
    Data 5 8 14 6 7 8 P Q R f J where
  zn : z ≠ 0
  light : f.rootMultiplicity 0 = 2
  heavy : f.rootMultiplicity z = 5
  small : Bound (inward 7 1) P (-70)
  large : Bound (inward 7 1) Q (-112)

/-- To move back to the initial light point we need to preserve only
the border of the weight. The inverse shifts have positive order. -/
def Pull (P Q U V : Plane K) (z : K) : Prop :=
  ∀ {p q m N i : ℕ} {v : K} {G : Plane K}, 0 < m →
    Value (center (-z) U^p) (G*center (-z) V^q) m N i v →
    ∃ T, border T = border G ∧ Value (P^p) (T*Q^q) m N i v

namespace Pull

theorem start (P Q : Plane K) (z : K) : Pull P Q (center z P) (center z Q) z := by
  intro p q m N i v G _ hv
  exact ⟨G,rfl,by simpa [center,subst_subst,add_assoc] using hv⟩

theorem push (h : Pull P Q U V z) (hi : 0 < i) (a : K) :
    Pull P Q (subst (x K) (shiftY i a) U) (subst (x K) (shiftY i a) V) z := by
  intro p q m N j v G hm hv
  let s := subst (x K) (shiftY i (-a))
  have hu (W : Plane K) :
      s (center (-z) (subst (x K) (shiftY i a) W)) = center (-z) W := by
    simp only [s,center,subst_subst,subst_x,shiftY,map_add,subst_y,map_mul,map_pow,
      subst_C,map_neg]
    congr 2
    ring
  have hv' : Value (center (-z) U^p) (s G*center (-z) V^q) m N j v := by
    simpa only [map_mul,map_pow,hu] using
      (show Value (s _) (s _) m N j v from hv.shift hm hi (-a))
  obtain ⟨T,hT,hv⟩ := h hm hv'
  refine ⟨T,hT.trans ?_,hv⟩
  rw [show s G = subst (x K) (shiftY i (-a)) G from rfl,border_subst]
  simp [shiftY,hi.ne']

theorem chain (path : Shifts 5 8 6 5 (center z P) (center z Q) U V) :
    Pull P Q U V z := by
  induction path with
  | refl => exact start P Q z
  | push _ t _ _ _ ih => exact ih.push t.ap _

end Pull

/-- Normalize the common polynomial prefix so that the quintuple
point has slope 11/4, and the reverse support has slope two. -/
structure Lowered (P Q U V : Plane K) (z : K) : Prop where
  pull : Pull P Q U V z
  first : border U = (X^5*(X+C z)^2)^5
  second : border V = (X^5*(X+C z)^2)^8
  small : Bound (inward 11 4) U (-275)
  large : Bound (inward 11 4) V (-440)
  p : Level (dir 1 2) U 35
  q : Level (dir 1 2) V 56

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem input (h : Branch P Q H z 42 5 8 35 7 7 1 14 6 5) :
    ∃ (U V W : Plane K) (f : K[X]) (J t : K), Mother U V W f J t := by
  obtain ⟨a,b,W,J,g⟩ := Cover.full_coordinates h (γ := 8) rfl rfl
  have hz := pow_ne_zero 7 h.root_ne
  refine ⟨_,_,W,_,_,_,g,hz,?_,?_,Cover.original_bound h.leading_left.bound a,
    Cover.original_bound h.leading_right.bound b⟩
  · rw [GD.unit_order h.col_ne]
    have := h.col_zero
    omega
  rw [GD.unit_order h.col_ne,h.col_order]

theorem Mother.lower (h : Mother P Q R f J z) : ∃ U V, Lowered P Q U V z := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart h.heavy (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 11 4) (by decide)
  let F := f.comp (X+C z)
  have hf : F = X^5*(X+C z)^2 := by
    unfold F
    rw [two_roots h.monic h.zn h.degree h.light h.heavy,
      mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm]
  have hn : F ≠ 0 := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have hd : F.natDegree = 7 := by
    rw [show F = f.comp _ from rfl,natDegree_comp,h.degree,natDegree_X_add_C,mul_one]
  have hm : F.rootMultiplicity 0 = 5 := by
    rw [show F = f.comp _ from rfl,rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree,h.heavy]
  have hu : Upper 35 56 2 6 U V (F^5) (F^8) J := by
    refine ⟨?_,?_,pow_ne_zero _ hn,pow_ne_zero _ hn,by decide,by decide,
      by rw [natDegree_pow,hd],?_,by decide,by decide,by norm_num; intros; omega,h.jn,
      path.keep (h.centered z)⟩
    · rw [path.border_eq.1,border_center,h.first,pow_comp]
    · rw [path.border_eq.2,border_center,h.second,pow_comp]
    apply not_full_of_order (pow_ne_zero _ hn) (z := 0)
    · rw [order_pow hn,hm]; decide
    rw [order_pow hn,hm,natDegree_pow,hd]; decide
  have hp : Level (dir 1 8) U 35 := by
    have h₁ := h.table.first.subst (bound_x _ _) (bound_center (by decide) z)
    have h₂ := h.table.second.subst (bound_x _ _) (bound_center (by decide) z)
    exact (path.bounds (w := dir 1 8) (by intro i _ hi; rw [dir_zero,dir_one]; omega) h₁ h₂).1
  obtain ⟨W,T,hT,hw,h₁,h₂,h₃,h₄⟩ := hu.lower_preserving (fun A B => Pull P Q A B z)
    (fun a hi h => h.push (by omega) a) (Pull.chain path) (by decide) hp
    (by intro i hi; rw [inward_zero,inward_one]; omega) t.first t.second
  rw [hf] at hw
  exact ⟨_,_,hT,hw.first,hw.second,h₁,h₂,h₃,h₄⟩

end J2.FiveEight
