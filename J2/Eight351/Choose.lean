module

public import J2.Eight351.Ratios
public import J2.Eight351.Dilate

/-! # Changing scale so that all six values are polynomials in the parameter -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}


variable [CharP K 19] {i l r s v t y u a : K}

theorem normalized (he : clockOp (cubic z w) M R = C d) (hd : d ≠ 0)
    (hs : Shape M R) (hj : (j:K) ≠ 0) (h : Ratios z w (-(j:K)^2) r s M)
    (h₀ : 1-r-6*(s/j) ≠ 0) :
    ∃ (t y u v Z W S a : K) (F G : K[X]), Chart t y u v Z W S a j F G := by
  have hn := regular hd he
  obtain ⟨hp,hq⟩ := others he hn h
  obtain ⟨t,y,hy,h₁,h₂,h₃⟩ := param (on_conic h hj) h₀
  let u := r*y
  let v := s/j*y
  let Z := y*y
  let W := -(u*u)
  let S := y*u*v
  have hu : u ≠ 0 := mul_ne_zero h.rn hy
  have hv : v ≠ 0 := mul_ne_zero (div_ne_zero h.sn hj) hy
  have ht : S ≠ 0 := mul_ne_zero (mul_ne_zero hy hu) hv
  have hz : Z ≠ 0 := mul_ne_zero hy hy
  have hw : W ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hu hu)
  let b := z/Z
  have hb : b ≠ 0 := div_ne_zero hn.zn hz
  have hZ : b*Z = z := div_mul_cancel₀ _ hz
  have hW : b*W = w := by
    rw [show W = -(r^2*Z) by unfold W u Z; ring]
    linear_combination -r^2*hZ - h.square
  have hne : Z ≠ W := by
    intro eq
    exact hn.zw (by rw [← hZ,← hW,eq,sub_self])
  obtain ⟨a,ha,hdg⟩ : ∃ a : K, a ≠ 0 ∧
      ((a = S*S ∧ M.natDegree < 3 ∧ R.natDegree < 7) ∨
        (a = S^6 ∧ M.natDegree < 6 ∧ R.natDegree < 6)) := by
    rcases hs with h|h
    · exact ⟨S*S,mul_ne_zero ht ht,.inl ⟨rfl,h⟩⟩
    exact ⟨S^6,pow_ne_zero _ ht,.inr ⟨rfl,h⟩⟩
  have hm := hn.wz
  have hr := (units_at he hd (by simp : w ∈ [z,w,0])).2
  let A := a*y^3/M.eval w
  let B := a*(j*v*u)/R.eval w
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hy)) hm
  have hB : B ≠ 0 := div_ne_zero (mul_ne_zero ha (mul_ne_zero (mul_ne_zero hj hv) hu)) hr
  have eA : A*M.eval w = a*y^3 := div_mul_cancel₀ _ hm
  have eB : B*R.eval w = a*(j*v*u) := div_mul_cancel₀ _ hr
  refine ⟨t,y,u,v,Z,W,S,a,dilate A b M,dilate B b R,⟨h₁,h₂,h₃,rfl,rfl,rfl⟩,
    hz,hw,hne,ht,dilate_source he hd hA hb hB hZ hW,?_,?_,?_,?_⟩
  · rw [dilate_degree hA hb,dilate_degree hB hb]
    exact hdg
  · rw [dilate_eval,dilate_eval,hZ,h.pair]
    constructor
    · unfold u
      linear_combination r^3*eA
    apply mul_left_cancel₀ h.rn
    unfold u at eB
    linear_combination B*hp + eB
  · rw [dilate_eval,dilate_eval,hW]
    exact ⟨eA,eB⟩
  rw [dilate_eval,dilate_eval,mul_zero,h.third]
  have hV : (j:K)*v = s*y := by unfold v; field_simp
  rw [hV] at eB ⊢
  constructor
  · unfold Z W u
    linear_combination s*(1+r^2)*eA
  apply mul_left_cancel₀ h.sn
  linear_combination B*hq-eB

end Cert

end J2.Eight351
