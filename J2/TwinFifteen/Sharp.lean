module

public import J2.TwinFifteen.Weight

/-! # The first nonzero coefficient of the sixth Hankel determinant -/

@[expose] public section
noncomputable section
namespace J2.TwinFifteen
open Polynomial Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

def left : Index6 → ℕ := Sum.elim Fin.val (fun _ => 3)
def right : Index6 → ℕ := Sum.elim (fun _ => 3) Fin.val
def row : Index6 → ℕ := Sum.elim (fun i => 4*i.val) (fun i => 4*i.val)
def colStep (r : Index6) := 57+row r

def matching : Equiv.Perm Index6 :=
  Equiv.sumCongr (Equiv.swap 1 2) (Equiv.swap 1 2)

theorem costs : ∀ r s : Index6,
    let a := left r+left s
    let b := right r+right s
    let w := row r+colStep s
    a ≤ 6 ∧ b ≤ 6 ∧ w ≤ 73 ∧
      (s = matching r ∨ w < 57+4*a ∧ w < 57+4*b ∨ ¬3 ∣ w) ∧
      (s = matching r → (w = 57+4*a ∧ a ≤ 4 ∧ w < 57+4*b) ∨
        (w = 57+4*b ∧ b ≤ 4 ∧ w < 57+4*a)) := by
  decide +kernel

omit [CharZero K] [IsAlgClosed K] in
theorem orders (h : z ≠ 0) (w v : K) (i : Index6) :
    OrderAt 0 w (left i) (basis 0 w z v i) ∧ OrderAt z v (right i) (basis 0 w z v i) := by
  cases i with
  | inl i => exact side_order h.symm w v i
  | inr i => exact (side_order h v w i).symm

theorem Scene.entry (h : Scene P Q f J z)
    (h₀ : Fork (center 0 P) (center 0 Q) H w)
    (h₁ : Fork (center z P) (center z Q) U v) (r s : Index6)
    (hm : Read P (basis 0 w z v r*basis 0 w z v s*Q) P 60 512 A)
    (hi : 3*i ≤ row r+colStep s) :
    A.coeff i ≠ 0 ↔ 3*i = row r+colStep s ∧ s = matching r := by
  obtain ⟨ha,hb,hc,hd,he⟩ := costs r s
  obtain ⟨c,d,hc',hd',hs⟩ := h.pair hm (by omega : i < 512)
  obtain ⟨hL,hR⟩ := orders h.apart w v r
  obtain ⟨gL,gR⟩ := orders h.apart w v s
  have h₃ := hL.mul gL
  have h₄ := hR.mul gR
  rw [hs]
  by_cases hs : s = matching r
  · have hr := he hs
    rcases hi.eq_or_lt with eq | lt
    · refine iff_of_true ?_ ⟨eq,hs⟩
      rcases hr with ⟨e,hk,hl⟩ | ⟨e,hk,hl⟩
      · rw [before h₁ h₄ hb (eq.trans_lt hl) hd',add_zero]
        exact detected h₀ h₃ hk (eq.trans e) hc'
      rw [before h₀ h₃ ha (eq.trans_lt hl) hc',zero_add]
      exact detected h₁ h₄ hk (eq.trans e) hd'
    rw [before h₀ h₃ ha (by omega) hc',before h₁ h₄ hb (by omega) hd']
    simp [lt.ne]
  have hh : 3*i < 57+4*(left r+left s) ∧ 3*i < 57+4*(right r+right s) := by
    have hv : ∀ r s, row r+colStep s ≤ 57+4*(left r+left s) ∧
        row r+colStep s ≤ 57+4*(right r+right s) := by decide +kernel
    obtain ⟨h₅,h₆⟩ := hv r s
    rcases hd.resolve_left hs with ht|ht
    · exact ⟨hi.trans_lt ht.1,hi.trans_lt ht.2⟩
    have hi' := hi.lt_of_ne (fun ht' => ht ⟨i,ht'.symm⟩)
    exact ⟨hi'.trans_le h₅,hi'.trans_le h₆⟩
  rw [before h₀ h₃ ha hh.1 hc',before h₁ h₄ hb hh.2 hd']
  simp [hs]

theorem Scene.sharp (h : Scene P Q f J z) {M : ℕ → K[X]}
    (t : Minors.Table P Q P 60 512 5 M) : Sharp (principal M 6).det 130 := by
  obtain ⟨H,w,h₀⟩ := h.fork h.inner
  obtain ⟨U,v,h₁⟩ := h.fork h.outer
  apply t.permuted (finSumFinEquiv (m := 3) (n := 3)) (basis 0 w z v) (basis_low _ _ _ _) (basis_free h.apart.symm _ _)
    matching row colStep (by decide : 0 < 3)
  · simp [Fintype.sum_sum_type,Fin.sum_univ_succ,colStep,row]
  · decide +kernel
  intro r s A hm i hi
  exact h.entry h₀ h₁ r s hm hi

end J2.TwinFifteen
