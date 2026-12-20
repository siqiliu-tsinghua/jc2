module

public import J2.Residue.FifthSeries

/-! # Linear weights with the first polynomial in the denominator -/

@[expose] public section
noncomputable section
namespace J2

open Polynomial Residue

variable {K : Type*} [Field K] {P Q T H G R : Plane K} {L : Polynomial K}
    {z c' : K} {p r s b A u v D c M k i e F g w N : ℕ} {t : ℤ}
variable [CharZero K] [IsAlgClosed K]

theorem Horizontal.half_left (h : Horizontal P Q T r s A b)
    (hl : 2*(row T).rootMultiplicity z < b) :
    Bound (dir (-2) 1) (translateX z P)
      (↑(r*b:ℕ)-2*(slice P (r*b)).rootMultiplicity z) := by
  rw [h.top_orders.2.2]
  have n := h.translate z
  have hy := n.minimal.horizontal n.left
  by_cases hp : 0 < (row T).rootMultiplicity z
  · obtain ⟨_,_,hh⟩ := Opposite.first_slope n.minimal n.data.left_pos hp
      (n.minimal.horizontal n.left) (h.bottom z)
    obtain ⟨u,v,hc,hs⟩ := Opposite.primitive hh
    obtain ⟨_,_,_,he⟩ := hs.segment hc n.minimal n.data
    have ht := he.half n.minimal n.data hl
    intro i hi
    have h₁ := hs.top.bound i hi
    have h₂ := hy.bound i hi
    rw [wt_mixed] at h₁
    rw [wt_axis,Nat.cast_mul] at h₂
    rw [wt_dir,Nat.cast_mul,Nat.cast_mul]
    apply le_of_mul_le_mul_left _ hs.vp
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ v-2*u by omega)
    linear_combination 2*h₁+h₃
  rw [Nat.eq_zero_of_not_pos hp,mul_zero,Nat.cast_zero,mul_zero,sub_zero]
  intro i hi
  have hh := hy.bound i hi
  rw [wt_axis] at hh
  rw [wt_dir]
  omega

theorem Horizontal.only_weight_left (h : Horizontal P Q T r s A b)
    (hs : ∀ t : K, t ≠ 0 → 2*(row T).rootMultiplicity t < b)
    (hr : Fraction P (G*Q^p) (r*b) L R) (ha : L ≠ 0)
    (hg : Bound (axis 1) G 1) (hpow : 0 < p) :
    ∃ k : ℕ, L*slice P (r*b) ∣ slice R (r*b-1)*X^k := by
  obtain ⟨hp,_,ho⟩ := h.top_orders
  have hd := mul_ne_zero ha hp
  let k := (L*slice P (r*b)).rootMultiplicity 0
  refine ⟨k,?_⟩
  by_cases hn : slice R (r*b-1) = 0
  · rw [hn,zero_mul]; exact dvd_zero _
  apply GD.dvd_of_orders hd
  intro t
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ X_ne_zero))]
  by_cases he : t = 0
  · rw [he,order_pow X_ne_zero,simple_order (f := (X:Polynomial K)) (by simp) (by simp),mul_one]
    exact Nat.le_add_left _ _
  rw [rootMultiplicity_mul hd]
  have hb := hs t he
  have ht := hr.finite_weight (h.minimal.horizontal h.left).bound
    (h.translate t).minimal.keller hg hpow hp hn (by
      rw [ho,mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hb h.data.left_pos) (h.half_left hb)
  exact ht.trans (Nat.le_add_right _ _)

namespace Residue
open MvPolynomial

omit [CharZero K] [IsAlgClosed K] in
theorem square_bound_left (h : Opposite.Edge P Q H r s (3*b) b u v w c')
    (hy : Bound (axis 1) P (↑(r*b:ℕ))) (hl : 2*u ≤ v) :
    Bound (dir 1 (-2)) (center c' P) (↑(r*b:ℕ)) := by
  intro i hi
  have h₁ := h.first.bound i hi
  have h₂ := shift_bound hy c' i hi
  rw [Opposite.reverseDir,wt_dir,Nat.cast_mul,h.weight] at h₁
  rw [wt_axis,Nat.cast_mul] at h₂
  rw [wt_dir,Nat.cast_mul]
  push_cast at h₁
  apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr h.pp)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ v-2*u by omega)
  linear_combination h₁+h₃

theorem fifth_left (h : Horizontal P Q H r s (3*b) b)
    (hs : ∀ t : K, t ≠ 0 → 2*(row H).rootMultiplicity t < b)
    (hw : Bound (dir 1 (-2)) (center c' P) (↑(r*b:ℕ))) (a : K) (hpow : 0 < p) :
    ∃ (d : K) (L : Polynomial K) (R : Plane K), Fraction P (cubicWeight a c' d*Q^p) (r*b) L R ∧
      L ≠ 0 ∧ (∃ k : ℕ, L*slice P (r*b) ∣ slice R (r*b-1)*Polynomial.X^k) ∧
      (slice R (r*b-1) ≠ 0 →
        (slice R (r*b-1)).natDegree+3 ≤ (L*slice P (r*b)).natDegree) := by
  obtain ⟨ht,hd,_⟩ := h.top_orders
  have hy := (h.minimal.horizontal h.left).bound
  have hm := Nat.mul_pos h.data.left_pos h.pos
  rw [mul_left_comm] at hd
  obtain ⟨d,hd'⟩ := fifth_bound hy hm ht hd hw h.minimal.keller a hpow
  have hg := cubic_height a c' d
  obtain ⟨n,R,hr⟩ := fraction hy hm (hg.mul ((h.minimal.horizontal_right h.right).bound.pow p))
  have hn := pow_ne_zero n ht
  exact ⟨d,_,R,hr,hn,h.only_weight_left hs hr hn hg hpow,hd' hr hn⟩

theorem fifth_left_series (h : Branch P Q H z g r s M b u v D c k)
    (hh : Horizontal P Q T r s (3*b) b)
    (hs : ∀ a : K, a ≠ 0 → 2*(row T).rootMultiplicity a < b)
    {δ : K} (hw : Bound (dir 1 (-2)) (center δ P) (↑(r*b:ℕ)))
    (a : K) (hp : 0 < p) (hg : ∀ d, Bound (mixed u v) (cubicWeight a δ d) t)
    (ht : t+p*↑(s*D:ℕ) = F) (he : F+u = r*D+e) (hi : i < N) (hi' : e < v*3+i) :
    ∃ (U V B W : Plane K) (J d : K),
      Poles.Face r s D c b U V (GD.unitLeading (col H)) J ∧
      Piece U (reindex (mixed u v) t 1 (cubicWeight a δ d)*V^p) B W (r*b) N ∧
      border B = border U ∧ entry W i (r*b-1) = 0 ∧
      Cover.Character u v (r*D) U ∧
      Cover.Character u v F (reindex (mixed u v) t 1 (cubicWeight a δ d)*V^p) := by
  obtain ⟨d,L,R,hr,hl,⟨l,hdiv⟩,hd⟩ := fifth_left hh hs hw a hp
  obtain ⟨α,β,J,hα,hβ,hf⟩ := Cover.face_coordinates h
  have hm := Nat.mul_pos hh.data.left_pos hh.pos
  have h₁ : (slice (MvPolynomial.C α*reindex (mixed u v) (↑(r*D:ℕ)) 1 P) (r*b)).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show ((GD.unitLeading (col H))^r).natDegree = r*b by
      rw [Polynomial.natDegree_pow,hf.degree]),Polynomial.coeff_natDegree,(hf.monic.pow r).leadingCoeff]
  have h₂ : Bound (mixed u v) (cubicWeight a δ d*Q^p) F :=
    ht ▸ (hg d).mul (h.leading_right.bound.pow p)
  obtain ⟨B,W,hW,hB,hx⟩ := hr.cover (hh.minimal.horizontal hh.left) hm h.edge.pos
    h.leading_left.bound h₂ hα (pow_ne_zero p hβ) he (by omega : 0 < N) (h₁.trans_ne one_ne_zero)
  rw [h₁,map_one,one_mul] at hB
  have h₃ := Cover.from_mixed h.edge.pos h₂ (β^p)
  have h₄ : MvPolynomial.C (β^p)*reindex (mixed u v) F 1 (cubicWeight a δ d*Q^p) =
      reindex (mixed u v) t 1 (cubicWeight a δ d)*
        (MvPolynomial.C β*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q)^p := by
    rw [← ht,(hg d).reindex_mul (h.leading_right.bound.pow p),h.leading_right.bound.reindex_pow,
      mul_pow,map_pow,mul_left_comm]
  rw [h₄] at h₃ hW
  refine ⟨_,_,B,W,J,d,hf,hW,hB.symm,?_,Cover.from_mixed h.edge.pos h.leading_left.bound α,h₃⟩
  rw [← slice_coeff]
  exact hx.vanish (mul_ne_zero hl hh.top_orders.1) hdiv h.edge.pos hi hd hi'

theorem fifth_left_input {path : Sieve.Route}
    (h : Routed P Q H z r s (3*b) b M b u v D c k path)
    (hl : 3*b < path.endpoint+b)
    (hr : (Opposite.marks (3*b) b path.step 1).all (fun m => 2*m.p ≤ m.k) = true)
    (ht : ∀ i : Fin (3*b-path.endpoint+1), Sieve.lowerOK i.val b = true →
      D ∣ c*i.val → 2*i.val < b) :
    ∃ T δ, Horizontal P Q T r s (3*b) b ∧
      (∀ a : K, a ≠ 0 → 2*(row T).rootMultiplicity a < b) ∧
      Bound (dir 1 (-2)) (center δ P) (↑(r*b:ℕ)) := by
  obtain ⟨T,hh⟩ := h.centered.toNormal.horizontal_data
  obtain ⟨_,δ,_,_,_,_,he,_,hm⟩ := h.reverse
  refine ⟨T,δ,hh,?_,square_bound_left he (h.minimal.horizontal hh.left).bound
    (of_decide_eq_true (List.all_eq_true.mp hr _ hm))⟩
  intro a ha
  have ho := Cover.two_orders hh.ne ha
  rw [hh.degree,hh.order_zero h.centered] at ho
  obtain ⟨α,_,hα,_,hp,_⟩ := hh.powers
  have hd := h.toBranch.step_root (hh.minimal.horizontal hh.left) hα hp hh.ne a
  have he' : (row T).rootMultiplicity a < 3*b-path.endpoint+1 := by omega
  exact ht ⟨(row T).rootMultiplicity a,he'⟩ (hh.at_light (by omega)) hd

end Residue

end J2
