module

public import J2.Pivot.Groups

/-! # Critical products on a disc are invariant under polynomial translations -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {i : ℕ} {z : K} {p : K[X]}
    {P Q : Plane K}

theorem fiber_along (j : K →+* L) (u : L) (p : K[X]) :
    fiber j u (along p) = C (p.eval₂ j u) := by
  ext i
  rw [fiber_coeff,slice_along,coeff_C]
  by_cases hi : i = 0 <;> simp [hi,Ne.symm]

theorem fiber_arc (j : K →+* L) (u : L) (P : Plane K) (p : K[X]) :
    Scaled 1 (p.eval₂ j u) 1 (fiber j u P)
      (fiber j u (subst (x K) (y K+along p) P)) := by
  rw [Scaled,map_one,one_mul]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add,add_comp,hP,hQ,map_add,map_add]
  | mul_X P i ih =>
    rw [map_mul,mul_comp,ih,map_mul,map_mul]
    fin_cases i
    · change _ * (fiber _ _ (x K)).comp _ = _ * fiber _ _ (subst _ _ (x K))
      simp
    change _ * (fiber _ _ (y K)).comp _ = _ * fiber _ _ (subst _ _ (y K))
    simp [affine,fiber_along]

namespace Point
variable (h : Point K L)

theorem arc_close (p : K[X]) (hi : 0 < i) :
    h.Close (p.eval 0) (p.eval₂ h.ι (h.e^i)) := by
  have ht := (h.close_iff (p.eval 0) (p.eval₂ h.incl (h.t^i))).mpr (by
    rw [hom_eval₂,map_pow,h.red,zero_pow hi.ne']
    simpa using eval₂_at_apply (p := p) h.κ 0)
  change h.Close _ (h.O.subtype (p.eval₂ h.incl (h.t^i))) at ht
  rw [hom_eval₂,map_pow] at ht
  exact ht

theorem single_arc (hi : 0 < i) (hz : p.eval 0 = z) (P Q : Plane K) :
    h.single i P Q z =
      h.single i (subst (x K) (y K+along p) P) (subst (x K) (y K+along p) Q) 0 := by
  classical
  let v := p.eval₂ h.ι (h.e^i)
  have hv : h.Close z v := hz ▸ h.arc_close p hi
  have hc (x : L) : h.Close z (1*x+v) ↔ h.Close 0 x := by
    rw [Close,Close,one_mul,map_zero,sub_zero,add_sub_assoc]
    constructor
    · intro ht
      simpa using (h.ν.map_sub (x+(v-h.ι z)) (v-h.ι z)).trans_lt (max_lt ht hv)
    exact fun ht => (h.ν.map_add ..).trans_lt (max_lt ht hv)
  have hp (A : Plane K) : Scaled 1 v 1 (h.line i A)
      (h.line i (subst (x K) (y K+along p) A)) :=
    (fiber_arc h.ι (h.e^i) A p).deriv one_ne_zero (one_mul _).symm
  have hm : h.piece i P z =
      (h.piece i (subst (x K) (y K+along p) P) 0).map (fun x => 1*x+v) := by
    rw [piece,piece,block,block,← (hp P).roots one_ne_zero one_ne_zero,Multiset.filter_map]
    exact congrArg (Multiset.map _) (Multiset.filter_congr fun x _ => hc x)
  rw [single,single,hm,(hp Q).weights,map_one,one_pow,one_mul]

end Point

end J2.Pivot
