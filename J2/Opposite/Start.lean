module

public import J2.GD.Face
public import J2.Lower.Diagonal

/-! # The long side of the rectangle

Exchanging the variables lets us reuse the positive clock, the diagonal
obstruction, and the primitive slope convention on both sides.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
namespace Opposite

variable {K : Type*} [Field K] {P Q : Plane K}
  {r s A B g : ℕ} {u v : ℤ}

abbrev flip (P : Plane K) := subst (y K) (x K) P

def shift (c : K) : Plane K →ₐ[K] Plane K := subst (x K) (y K+C c)

theorem unflip (c : K) (P : Plane K) :
    flip (translateX c (flip P)) = shift c P := by
  simp only [flip,translateX,shift,subst_subst,subst_x,subst_y,map_add,subst_C]

theorem horizontal_clock [CharZero K] (h : Keller P Q) (hp : Top (axis 1) P A)
    (ha : 0 < A) : ∃ L, Clock 1 A (row (stripe P A)) L (1:K) := by
  have he : mixed 1 0 = axis 1 := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [axis]
  obtain ⟨L,hl,hj⟩ := h.aux hp (Nat.cast_pos.mpr ha) (by simp [axis])
  have ht := homogeneous_face (axis 1) (A:ℤ) P
  have hn := hp.ne
  rw [← he] at ht hn hl hj
  have hc := mixed_clock (u := 1) (v := 0) (by decide) (by decide) ha ht hn hl hj
  rw [he,Nat.cast_one] at hc
  exact ⟨_,hc⟩

theorem first_slope [CharZero K] (h : MinBad P Q) (hr : 0 < r) (hb : 0 < B)
    (hp : Top (axis 1) P (↑(r*A:ℕ)))
    (hl : Top (-axis 0) (stripe P (r*A)) (-(↑(r*B:ℕ)))) :
    ∃ u v, Rising P r B A u v := by
  have hn : ¬Bound (-axis 0) P (-(↑(r*B : ℕ))) := by
    obtain ⟨n,_,hm⟩ := h.keller.axis_term h.bad 1
    intro h'
    have hh := h' _ hm
    rw [wt_neg,wt_axis,Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1)] at hh
    have := Nat.mul_pos hr hb
    omega
  obtain ⟨u,v,hu,hv,hbd,m,hm,hlt⟩ := hp.bound.next hl.bound hn
  have he : u * (↑(r*A : ℕ)) + v * (-(↑(r*B : ℕ))) = r*(u*A-v*B) := by
    push_cast
    ring
  have ht := hl.to_blend hbd
  obtain ⟨n,hn,hen⟩ := hl.realized
  obtain ⟨hn',hwn⟩ := mem_face_iff.mp hn
  have hnew : n ∈ (face (mixed u v) (r*(u*A-v*B)) P).support := by
    apply mem_face_iff.mpr
    exact ⟨hn',by rw [mixed,wt_blend,hwn,hen,he]⟩
  rw [he] at ht hm
  refine ⟨u,v,hu,hv,ht,?_,m,hm,n,hnew,?_⟩
  · exact top_of_mem (fun i hi => hp.bound i (mem_face_iff.mp hi).1) hnew hwn
  · exact fun hmn => hlt.ne (by rw [hmn,hen])

theorem primitive (h : Rising P r B A u v) :
    ∃ p k : ℕ, Nat.Coprime p k ∧ Rising P r B A p k := by
  obtain ⟨i,j,c,hi,hj,hc,hcop,he,hf⟩ := reduce_pair h.up h.vp
  have hw : ∀ m, wt (mixed u v) m = c * wt (mixed i j) m := by
    intro m
    rw [wt_mixed,wt_mixed,he,hf]
    ring
  have hz : (r:ℤ)*(u*A-v*B) = c*(r*((i:ℤ)*A-(j:ℤ)*B)) := by rw [he,hf]; ring
  have hh := rescale_face hc.ne' hw hz P
  refine ⟨i,j,hcop,by omega,by omega,h.top.rescale hc hw hz,?_,?_⟩
  · rw [← hh]; exact h.height
  · rw [← hh]; exact h.wide

variable [CharZero K] [IsAlgClosed K]

theorem start (h : Normal P Q r s A B) :
    ∃ (c : K) (p k : ℕ),
      MinBad (translateX c (flip P)) (translateX c (flip Q)) ∧
      DegreeData (translateX c (flip P)).totalDegree (translateX c (flip Q)).totalDegree
        (A+B) r s ∧ Nat.Coprime p k ∧ Rising (translateX c (flip P)) r B A p k := by
  have hu := isWeightedHomogeneous_X K ordinary 1
  have hv := isWeightedHomogeneous_X K ordinary 0
  obtain ⟨h',e,f⟩ := h.minimal.affine Keller.id.swap (bound_of_homogeneous hu)
    (bound_of_homogeneous hv)
  have hl : MonoAt (leading (flip P)) (r*B) (r*A) := by
    rw [flip,leading_subst hu hv e]; exact h.left.swap
  have hp := h'.horizontal hl
  have ha := Nat.mul_pos h.data.left_pos (h.pos.trans h.gt)
  have hb := Nat.mul_pos h.data.left_pos h.pos
  have hw := homogeneous_face (axis 1) (↑(r*A:ℕ)) (flip P)
  obtain ⟨L,hL⟩ := horizontal_clock h'.keller hp ha
  have hd : (row (stripe (flip P) (r*A))).natDegree = r*B :=
    Nat.cast_injective ((row_top hw hp.ne).unique hl.stripe_top)
  have hdeg := hd.symm ▸ hb
  have ht : L.natDegree ≤ 1 := by
    by_contra! hlt
    have h₁ := hL.degree hdeg hlt
    have h₂ := Nat.mul_lt_mul_of_pos_left h.gt h.data.left_pos
    have h₃ := Nat.le_mul_of_pos_right (r*A) (by omega : 0 < L.natDegree)
    rw [one_mul,hd] at h₁
    exact h₂.not_ge (h₃.trans_eq h₁.symm)
  obtain ⟨c,hc⟩ := hL.linear_root hdeg ht
  have hx := (bound_x K ordinary).add ((bound_C ordinary c).mono (by simp [ordinary]))
  obtain ⟨h₁,e₁,f₁⟩ := h'.affine (translateX_keller c) hx (bound_y K ordinary)
  have hl' : MonoAt (leading (translateX c (flip P))) (r*B) (r*A) := by
    rw [leading_translate c e₁]; exact hl
  have ht' := h₁.horizontal hl'
  have low : Top (-axis 0) (stripe (translateX c (flip P)) (r*A)) (-(↑(r*B:ℕ))) := by
    rw [stripe_translate hp.bound,← hd,← hc]
    exact translateX_bottom c hw hp.ne
  obtain ⟨u,v,hs⟩ := first_slope h₁ h.data.left_pos h.pos ht' low
  obtain ⟨p,k,hcop,he⟩ := primitive hs
  exact ⟨c,p,k,h₁,by unfold translateX flip; rw [e₁,f₁,e,f]; exact h.data,hcop,he⟩

end Opposite
end J2
