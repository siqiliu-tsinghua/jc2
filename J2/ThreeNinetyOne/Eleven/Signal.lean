module

public import J2.ThreeNinetyOne.Eleven.Light

/-! # Two positive residues forced by an early split -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R S T : Plane K} {a b c d e s β J u v : K} {m n i j k t : ℕ}

structure Signal (P Q : Plane K) (β : K) : Prop where
  first : Value P Q 44 200 6 0
  second : ∃ a b c d e s : K, 6*(c+s) = -β ∧
    Value P ((test a b c d e s - C (c*s))*Q) 44 200 7 0

theorem Input.signal (h : Input P Q R β J) (hp : Level (dir 1 2) P 48)
    (ho : (faceCol (dir 1 2) 96 P).rootMultiplicity a = 24) : Signal P Q β := by
  obtain ⟨b,c,d,e,s,ha,h₁,h₂⟩ := h.pair hp ho
  have ht := top_of_mem hp h.guide.2.vertex (by simp [wt_idx])
  obtain ⟨r,hr⟩ := top_exists (dir 1 2) h.right.qn
  have hh := h.guide.1 (by decide) (by decide) ht hr
  have hq : Bound (dir 1 2) Q 120 := hr.bound.mono (by norm_num at hh; omega)
  obtain ⟨H,hH⟩ := table (n:=60) (γ:=2) h.data.table.monic (by decide) (by decide) hp hq
  obtain ⟨S,hS⟩ := table (n:=62) (γ:=2) h.data.table.monic (by decide) (by decide) hp
    ((test_bound a b c d e s).mul hq)
  have hz (i : ℕ) (hi : i = 6 ∨ i = 7) : Value P Q 44 200 i 0 := by
    have hh : Table P (1*Q) H 48 60 2 := by rw [one_mul]; exact hH
    simpa only [one_mul] using h.isolate hh (by omega) (vanish hp hH ha h₁ h₂ hi)
  have hs := h.isolate hS (by decide) (vanish_second hp hS ha h₁ h₂)
  have ht := hs.add ((hz 7 (.inr rfl)).pad (-(c*s)) 0)
  refine ⟨hz 6 (.inl rfl), a,b,c,d,e,s,h.mean ha h₁ h₂,?_⟩
  simpa [add_mul, sub_eq_add_neg] using ht

end J2.ThreeNinetyOne.Eleven
