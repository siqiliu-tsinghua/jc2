module

public import J2.Minors.Nodes

/-! # Exact factors of moving weights at a chosen centre -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {s t : Finset K} {z u : K}
    {i j : ℕ} {F G : Plane K}

/-- Remove the specified number of copies of the tangent line.
The remaining factor is nonzero at the marked point on the border. -/
def OrderAt (z u : K) (i : ℕ) (F : Plane K) : Prop :=
  ∃ W, F = Cubic.line z u^i*W ∧ (border W).eval z ≠ 0

theorem OrderAt.mul (h : OrderAt z u i F) (g : OrderAt z u j G) :
    OrderAt z u (i+j) (F*G) := by
  obtain ⟨A,ha,hn⟩ := h
  obtain ⟨B,hb,hm⟩ := g
  exact ⟨A*B,by rw [ha,hb,pow_add]; ring,by rw [map_mul,eval_mul]; exact mul_ne_zero hn hm⟩

theorem lines_order (α : K → K) (s : Finset K) (z : K) :
    OrderAt z (α z) (if z ∈ s then 1 else 0) (lines α s) := by
  split
  next hz => exact ⟨lines α (s.erase z),by rw [pow_one,lines_split α hz],
    by rw [lines_border]; exact nodes_eval (by simp)⟩
  next hz => exact ⟨lines α s,by simp,by rw [lines_border]; exact nodes_eval hz⟩

def centre : Slot s t → K :=
  Sum.elim Subtype.val Subtype.val

def depth (z : K) : Slot s t → ℕ :=
  Sum.elim (fun i => if z ∈ s.erase i.val then 1 else 0)
    (fun i => (if z ∈ s then 1 else 0)+(if z ∈ t.erase i.val then 1 else 0))

theorem probes_order (α : K → K) (z : K) (r : Slot s t) :
    OrderAt z (α z) (depth z r) (probes α s t r) := by
  cases r with
  | inl i => exact lines_order α (s.erase i.val) z
  | inr i => exact (lines_order α s z).mul (lines_order α (t.erase i.val) z)

omit [Field K] in
theorem depth_le (z : K) (r : Slot s t) : depth z r ≤ 2 := by
  cases r <;> simp only [depth,Sum.elim_inl,Sum.elim_inr] <;> split_ifs <;> decide

theorem test_border {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (z u : K) (T W : Plane K) :
    border (test a b z u T W) = C ((border W).eval z) := by
  induction W using MvPolynomial.induction_on with
  | C c => simp [test]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,eval_add,map_add]
  | mul_X f i ih =>
    rw [map_mul,map_mul,ih,map_mul,eval_mul,map_mul]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change _ * border (test _ _ _ _ _ (x K)) = _ * C ((border (x K)).eval z)
      simp [test,hb.ne']
    change _ * border (test _ _ _ _ _ (y K)) = _ * C ((border (y K)).eval z)
    simp [test,ha.ne',hb.ne',show 2*b ≠ 0 by omega]

/-- At the slope 3/2 only the linear displacement precedes the terminal chart. -/
theorem OrderAt.triple (h : OrderAt z u i F) (T : Plane K) :
    ∃ W, test 3 2 z u T F = x K^(3*i)*W ∧ ∃ w : K, w ≠ 0 ∧ border W = C w*X^i := by
  obtain ⟨G,hg,hn⟩ := h
  have hl : test 3 2 z u T (Cubic.line z u) = x K^3*(y K+x K*T) := by
    simp only [test,Cubic.line,map_sub,map_mul,subst_x,subst_y,subst_C]
    ring
  refine ⟨(y K+x K*T)^i*test 3 2 z u T G,?_,_,hn,?_⟩
  · rw [hg,map_mul,map_pow,hl,mul_pow,← pow_mul,mul_assoc]
  rw [map_mul,test_border (by decide) (by decide)]
  rw [map_pow,map_add,border_y,map_mul,border_x,zero_mul,add_zero,mul_comm]

/-- At slope 7/3, vanishing through the first displacement gives six steps. -/
theorem OrderAt.double (h : OrderAt z u i F) (T : Plane K) :
    x K^(6*i) ∣ test 7 3 z u T F := by
  obtain ⟨G,hg,_⟩ := h
  have hl : test 7 3 z u T (Cubic.line z u) = x K^6*(x K*y K+T) := by
    simp only [test,Cubic.line,map_sub,map_mul,subst_x,subst_y,subst_C]
    ring
  rw [hg,map_mul,map_pow,hl,mul_pow,← pow_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end J2.Minors
