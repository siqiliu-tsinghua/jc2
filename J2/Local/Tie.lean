module

public import J2.Local.Chart

/-! # The first positive slope of a local pair -/

@[expose] public section
noncomputable section
open MvPolynomial
open scoped Pointwise
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {r s D c k l a b : ℕ}
  {w : Weight} {R S : ℤ}

theorem top_C_X_pow (w : Weight) {J : K} (hn : J ≠ 0) (n : ℕ) :
    Top w (C J * x K^n) (n*w 0) :=
  ((top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)).pow n).C_mul hn

theorem Starts.horizontal (h : Starts P k) : Top (-axis 0) P 0 := by
  apply top_of_mem _ h.mem (by simp)
  intro m hm
  rw [wt_neg,wt_axis]; omega

theorem Starts.low (h : Starts P k) : Top (-axis 1) (face (-axis 0) 0 P) (-(k:ℤ)) := by
  apply top_of_mem _ (mem_face_iff.mpr ⟨h.mem,by simp⟩) (by simp)
  intro m hm
  obtain ⟨hm',he⟩ := mem_face_iff.mp hm
  rw [wt_neg,wt_axis] at he ⊢
  have := h.le hm' (by omega)
  omega

theorem Starts.base (h : Starts P k) :
    idx 0 k ∈ (face (inward a b) (-((a:ℤ)*k)) P).support :=
  mem_face_iff.mpr ⟨h.mem,by simp [wt_inward]⟩

theorem Starts.top (h : Starts P k) (hp : Bound (inward a b) P (-((a:ℤ)*k))) :
    Top (inward a b) P (-((a:ℤ)*k)) :=
  ⟨hp,support_nonempty.mp ⟨_,h.base⟩⟩

theorem Chart.source_top (h : Chart P Q r s D c k) (w : Weight) :
    Top w (localJac (↑(r*D : ℕ)) (↑(s*D : ℕ)) P Q) ((↑((r+s)*D-c : ℕ))*w 0) := by
  obtain ⟨J,hn,he⟩ := h.equation
  rw [he]
  exact top_C_X_pow w hn _

theorem Chart.lower_term (h : Chart P Q r s D c k) :
    ¬Bound (-axis 1) (P * Q) (-(↑(r*k : ℕ)) + -(↑(s*k : ℕ))) := by
  intro hb
  obtain ⟨p,hp⟩ := top_exists (-axis 1) h.first.nonzero
  obtain ⟨q,hq⟩ := top_exists (-axis 1) h.second.nonzero
  have hsum := (hp.mul hq).le hb
  have hle := (h.source_top (-axis 1)).le (hp.bound.localJac hq.bound _ _)
  simp [axis] at hle
  have hr := Nat.mul_le_mul_right k h.left
  have hs := Nat.mul_le_mul_right k h.right
  have hk := h.kp
  omega

theorem blend_inward (a b : ℤ) : blend (-axis 0) (-axis 1) b a = inward a b := by
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl <;> simp [blend,axis]

abbrev front (P : Plane K) (k a b : ℕ) : Plane K :=
  face (inward a b) (-((a:ℤ)*k)) P

/-- The upper bounds retain both old points. A new term occurs in at
least one factor. -/
structure Tie (P Q : Plane K) (r s k a b : ℕ) : Prop where
  ap : 0 < a
  bp : 0 < b
  coprime : Nat.Coprime a b
  first : Bound (inward a b) P (-((a:ℤ)*(r*k : ℕ)))
  second : Bound (inward a b) Q (-((a:ℤ)*(s*k : ℕ)))
  wide : Wide (front P (r*k) a b) ∨ Wide (front Q (s*k) a b)

theorem Chart.tie (h : Chart P Q r s D c k) :
    ∃ a b : ℕ, Tie P Q r s k a b := by
  have hp := h.first.horizontal
  have hq := h.second.horizontal
  have hf := h.first.low
  have hg := h.second.low
  obtain ⟨u,v,hu,hv,hb,m,hm,hlt⟩ :=
    (hp.mul hq).bound.next (hp.refine_mul hq hf hg).bound h.lower_term
  obtain ⟨hp',hq'⟩ := hp.upper_next hq hf hg hb
  obtain ⟨a,b,d,ha,hb',hd,hcop,rfl,rfl⟩ := reduce_pair hv hu
  rw [blend_inward] at hp' hq' hm
  have hw : ∀ m, wt (inward (d*a) (d*b)) m = d*wt (inward a b) m := by
    intro n; rw [wt_inward,wt_inward]; ring
  have he (n : ℕ) : d*b*0 + d*a*(-(n:ℤ)) = d*(-((a:ℤ)*n)) := by ring
  have h₁ := hp'.rescale hd hw (he (r*k))
  have h₂ := hq'.rescale hd hw (he (s*k))
  refine ⟨a,b,ha,hb',hcop,h₁.bound,h₂.bound,?_⟩
  rw [rescale_face hd.ne' hw (show d*b*(0+0)+d*a*(-(↑(r*k : ℕ)) + -(↑(s*k : ℕ))) =
      d*(-((a:ℤ)*(r*k : ℕ)) + -((a:ℤ)*(s*k : ℕ))) by ring),
      h₁.bound.face_mul h₂.bound] at hm
  by_contra! hn
  obtain ⟨i,j,hij⟩ := (not_wide_iff h₁.ne).mp hn.1
  obtain ⟨i',j',hij'⟩ := (not_wide_iff h₂.ne).mp hn.2
  obtain ⟨m₁,hm₁,m₂,hm₂,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  have hx := (hij.eq hm₁).trans (hij.eq h.first.base).symm
  have hy := (hij'.eq hm₂).trans (hij'.eq h.second.base).symm
  rw [hx,hy,wt_neg,wt_axis,Finsupp.add_apply,idx_right,idx_right,Nat.cast_add] at hlt
  omega

end J2
