module

public import J2.Approx.FoldLog

/-! # Reindexing a convolution in the full degree chart -/

@[expose] public section
noncomputable section
namespace J2.Fold
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q : Plane K} {u v i j k m a b : ℕ}

/-- The monomial indexed by (k,m) after removing the leading power of Y. -/
def At (u k m i j : ℕ) : Prop := i+m = 6*k ∧ j+5*k = u+m

def read (u : ℕ) (P : Plane K) (k m : ℕ) :=
  if m ≤ 6*k ∧ 5*k ≤ u+m then entry P (6*k-m) (u+m-5*k) else 0

abbrev Lower (u : ℕ) (P : Plane K) := Bound (inward 6 5) P (-((6:ℤ)*u))

theorem At.read_eq (h : At u k m i j) (P : Plane K) : read u P k m = entry P i j := by
  unfold At at h
  rw [read,ite_eq_left (by omega),show 6*k-m = i by omega,show u+m-5*k = j by omega]

theorem of_read (h : read u P k m ≠ 0) : At u k m (6*k-m) (u+m-5*k) := by
  unfold read at h
  split at h
  · unfold At; omega
  · contradiction

theorem of_entry (hp : Lower u P) (h : entry P i j ≠ 0) :
    At u (i+j-u) (5*i+6*j-6*u) i j := by
  have ht := hp _ (mem_support_iff.mpr h)
  rw [wt_inward,idx_left,idx_right] at ht
  unfold At
  omega

theorem off (hl : Level (dir 1 1) P (u+v)) (hk : v < k) : read u P k m = 0 := by
  by_contra h
  have he := of_read h
  rw [he.read_eq] at h
  have hh := hl _ (mem_support_iff.mpr h)
  rw [wt_dir,idx_left,idx_right,dir_one] at hh
  unfold At at he
  omega

abbrev Kernel (K : Type*) := ℕ → ℕ → ℕ → ℕ → K
abbrev Series (K : Type*) := ℕ → ℕ → K

def row (F G : Series K) (w : Kernel K) (k m : ℕ) :=
  ∑ a ∈ Finset.range (k+1), ∑ b ∈ Finset.range (m+1),
      w a b (k-a) (m-b) * F a b * G (k-a) (m-b)

theorem row_supported {w : Kernel K} (hn : row (read u P) (read v Q) w k m ≠ 0) :
    At (u+v) k m (6*k-m) (u+v+m-5*k) := by
  by_contra h
  apply hn
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  by_contra ht
  have h₁ := of_read (right_ne_zero_of_mul (left_ne_zero_of_mul ht))
  have h₂ := of_read (right_ne_zero_of_mul ht)
  simp only [Finset.mem_range] at ha hb
  unfold At at *
  omega

theorem row_eq (hp : Lower u P) (hq : Lower v Q) (ht : At (u+v) k m i j)
    (w W : Kernel K) (hw : ∀ a b c d x y z t, At u a b x y → At v c d z t →
      w a b c d = W x y z t) :
    row (read u P) (read v Q) w k m = row (entry P) (entry Q) W i j := by
  let f (p : ℕ × ℕ) := w p.1 p.2 (k-p.1) (m-p.2) *
    read u P p.1 p.2 * read v Q (k-p.1) (m-p.2)
  let g (p : ℕ × ℕ) := W p.1 p.2 (i-p.1) (j-p.2) *
    entry P p.1 p.2 * entry Q (i-p.1) (j-p.2)
  let box (a b : ℕ) := Finset.range (a+1) ×ˢ Finset.range (b+1)
  have he {a b x y : ℕ} (h : At u a b x y) (h' : At v (k-a) (m-b) (i-x) (j-y)) :
      f (a,b) = g (x,y) := by
    simp only [f,g,h.read_eq,h'.read_eq,hw _ _ _ _ _ _ _ _ h h']
  suffices ∑ p ∈ box k m, f p = ∑ p ∈ box i j, g p by
    simpa only [box,Finset.sum_product,f,g,row] using this
  apply Finset.sum_bij_ne_zero (fun p _ _ => (6*p.1-p.2,u+p.2-5*p.1))
  · rintro ⟨a,b⟩ hm hn
    have h := of_read (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have g' := of_read (right_ne_zero_of_mul hn)
    simp only [box,Finset.mem_product,Finset.mem_range,At] at *
    omega
  · rintro ⟨a,b⟩ _ h₁ ⟨c,d⟩ _ h₂ hl
    have ha := of_read (right_ne_zero_of_mul (left_ne_zero_of_mul h₁))
    have hc := of_read (right_ne_zero_of_mul (left_ne_zero_of_mul h₂))
    simp only [At,Prod.mk.injEq] at ha hc hl ⊢
    omega
  · rintro ⟨x,y⟩ hm hn
    have h := of_entry hp (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h' := of_entry hq (right_ne_zero_of_mul hn)
    refine ⟨(x+y-u,5*x+6*y-6*u),?_,?_,?_⟩
    · simp only [box,Finset.mem_product,Finset.mem_range,At] at *
      omega
    · rw [he h (by simp only [box,Finset.mem_product,Finset.mem_range,At] at *; omega)]
      exact hn
    · simp only [At,Prod.mk.injEq] at h ⊢
      omega
  · rintro ⟨a,b⟩ hm hn
    have h := of_read (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h' := of_read (right_ne_zero_of_mul hn)
    apply he h
    simp only [box,Finset.mem_product,Finset.mem_range,At] at *
    omega

end J2.Fold
