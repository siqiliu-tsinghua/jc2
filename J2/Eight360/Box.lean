module

public import J2.Eight360.Relay
public import J2.Octuple.Finish

/-! # The inner box of degree 27 forbids a pair or a triple -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Eightfold
variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {α β c v : K} {B R : Plane K}
variable [CharZero K] [IsAlgClosed K]

theorem Relay.inside (t : Relay P Q f J α β)
    (ht : Joint (atInfinity 240 P) (atInfinity 360 Q)) :
    ∃ U V, Face 2 3 3 2 27 U V f J ∧ Bound (axis 0) U 6 ∧ Bound (axis 0) V 9 := by
  obtain ⟨p,hp,h₁,h₂⟩ := t.toInput.box ht
  refine ⟨_,_,t.inner.move hp,?_,?_⟩
  · rw [fromP,map_mul,translateY,subst_C]
    exact h₁.C_mul α
  rw [fromQ,map_mul,translateY,subst_C]
  exact h₂.C_mul β

theorem pair_box (g : Face 2 3 3 2 27 P Q f J)
    (hu : Bound (axis 0) P 6) (hv : Bound (axis 0) Q 9)
    (hne : z ≠ w) (hz : f.rootMultiplicity z = 8) (hw : f.rootMultiplicity w = 8)
    (hr : ∀ x, x ≠ z → x ≠ w → f.rootMultiplicity x ≤ 1) : False := by
  have hm : Many 27 (center z P) (center z Q) (f.comp (X+C z)) J := by
    refine ⟨g.translate z,?_,?_⟩
    · rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
    intro t
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    by_cases ht : t+z = z
    · exact .inr (ht.symm ▸ hz)
    by_cases ht' : t+z = w
    · exact .inr (ht'.symm ▸ hw)
    exact .inl (hr _ ht ht')
  obtain ⟨H,M,hs⟩ := hm.square (center_bound hu z) (center_bound hv z)
  have hd := hs.degree
  rw [hm.degree] at hd
  have hlo := hs.lower (by omega)
  have hh (a : K) (ha : f.rootMultiplicity a = 8) : 0 < H.rootMultiplicity (a-z) := by
    have he := hs.order (a-z)
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,sub_add_cancel,ha] at he
    have := hs.orders (a-z)
    omega
  have h₀ := hh z hz
  have h₁ := hh w hw
  rw [sub_self] at h₀
  have h₂ := Cover.two_orders hs.heavy (sub_ne_zero.mpr hne.symm)
  obtain ⟨E,c,d,hc,he⟩ := hs.eqn
  have hm' : M.natDegree = 11 := by omega
  have hl : (C d*H^4).natDegree < (C c*M).natDegree := by
    rw [natDegree_C_mul hc,hm']
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_pow]; omega)
  have he' := congrArg natDegree he
  rw [natDegree_sub_eq_left_of_natDegree_lt hl,natDegree_C_mul hc,hm',
      ← map_ofNat (C : K →+* Polynomial K) 3,natDegree_C_mul (by norm_num : (3:K) ≠ 0),
      natDegree_pow] at he'
  omega

end J2.Eight360
