module

public import J2.Fourteen360.Raw
public import J2.Fold.Reduction

/-! # Ordering coefficients by codimension in the terminal column -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q : Plane K} {u v i j k m a b : ℕ}

def Place (u k m i j : ℕ) : Prop := i = m ∧ j+k = u
def rev (u : ℕ) (P : Plane K) (k m : ℕ) := if k ≤ u then entry P m (u-k) else 0

theorem Place.read_eq (h : Place u k m i j) (P : Plane K) : rev u P k m = entry P i j := by
  unfold Place at h
  rw [rev,ite_eq_left (by omega),show m = i by omega,show u-k = j by omega]

theorem of_rev (h : rev u P k m ≠ 0) : Place u k m m (u-k) := by
  unfold rev at h
  split at h
  · unfold Place; omega
  contradiction

theorem of_coefficient (hp : Bound (axis 1) P (↑u)) (h : entry P i j ≠ 0) :
    Place u (u-j) i i j := by
  have ht := hp _ (mem_support_iff.mpr h)
  rw [wt_axis,idx_right] at ht
  unfold Place
  omega

theorem reversed_row (hp : Bound (axis 1) P (↑u)) (hq : Bound (axis 1) Q (↑v)) (ht : Place (u+v) k m i j)
    (w W : Kernel K) (hw : ∀ a b c d x y z t, Place u a b x y → Place v c d z t →
      w a b c d = W x y z t) :
    Fold.row (rev u P) (rev v Q) w k m = Fold.row (entry P) (entry Q) W i j := by
  let f (p : ℕ × ℕ) := w p.1 p.2 (k-p.1) (m-p.2) *
    rev u P p.1 p.2 * rev v Q (k-p.1) (m-p.2)
  let g (p : ℕ × ℕ) := W p.1 p.2 (i-p.1) (j-p.2) *
    entry P p.1 p.2 * entry Q (i-p.1) (j-p.2)
  let box (a b : ℕ) := Finset.range (a+1) ×ˢ Finset.range (b+1)
  have he {a b x y : ℕ} (h : Place u a b x y) (h' : Place v (k-a) (m-b) (i-x) (j-y)) :
      f (a,b) = g (x,y) := by
    simp only [f,g,h.read_eq,h'.read_eq,hw _ _ _ _ _ _ _ _ h h']
  suffices ∑ p ∈ box k m, f p = ∑ p ∈ box i j, g p by
    simpa only [box,Finset.sum_product,f,g,Fold.row] using this
  apply Finset.sum_bij_ne_zero (fun p _ _ => (p.2,u-p.1))
  · rintro ⟨a,b⟩ hm hn
    have h := of_rev (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have g' := of_rev (right_ne_zero_of_mul hn)
    simp only [box,Finset.mem_product,Finset.mem_range,Place] at *
    omega
  · rintro ⟨a,b⟩ _ h₁ ⟨c,d⟩ _ h₂ hl
    have ha := of_rev (right_ne_zero_of_mul (left_ne_zero_of_mul h₁))
    have hc := of_rev (right_ne_zero_of_mul (left_ne_zero_of_mul h₂))
    simp only [Place,Prod.mk.injEq] at ha hc hl ⊢
    omega
  · rintro ⟨x,y⟩ hm hn
    have h := of_coefficient hp (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h' := of_coefficient hq (right_ne_zero_of_mul hn)
    refine ⟨(u-y,x),?_,?_,?_⟩
    · simp only [box,Finset.mem_product,Finset.mem_range,Place] at *
      omega
    · rw [he h (by simp only [box,Finset.mem_product,Finset.mem_range,Place] at *; omega)]
      exact hn
    · have hh : y+(u-y) = u := h.2
      exact Prod.ext rfl (show u-(u-y) = y by omega)
  · rintro ⟨a,b⟩ hm hn
    have h := of_rev (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h' := of_rev (right_ne_zero_of_mul hn)
    apply he h
    simp only [box,Finset.mem_product,Finset.mem_range,Place] at *
    omega



def kernel (u v : ℕ) : Kernel ℤ :=
  fun a b c d => ((b:ℤ)-u)*(10-c)+(v-(d:ℤ))*(6-a)

theorem rev_jac (hp : Terminal 3 P) (hq : Terminal 5 Q) (hk : k ≤ 16) (u v m : ℕ) :
    Fold.row (rev 6 P) (rev 10 Q) (coeffs (kernel u v)) k m =
      entry (-(y K*localJac u v P Q)) m (16-k) := by
  let W : Kernel K := fun a b c d => b*((v:K)-c)-((u:K)-a)*d
  have ht : Place (6+10) k m m (16-k) := by unfold Place; omega
  rw [reversed_row hp.vertical hq.vertical ht _ W]
  · have he : -(y K*localJac u v P Q) = (X 1*pderiv 1 P)*radial v Q -
        radial u P*(X 1*pderiv 1 Q) := by unfold localJac y; ring
    rw [he,entry_sub,entry_mul,entry_mul]
    simp only [Fold.row,W,Check.entry_euler,Check.entry_radial,idx_right,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    ring
  intro a b c d x y z t h h'
  have he : (y:K)+a = 6 := by simpa using congrArg (Nat.cast : ℕ → K) (show y+a = 6 from h.2)
  have hf : (t:K)+c = 10 := by simpa using congrArg (Nat.cast : ℕ → K) (show t+c = 10 from h'.2)
  unfold W Fold.coeffs kernel
  rw [h.1,h'.1]
  push_cast
  linear_combination ((u:K)-b)*hf - ((v:K)-d)*he

end J2.Fourteen360
