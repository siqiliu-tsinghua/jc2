module

public import J2.TwentyThree.Angles

/-! # The exterior pole bound for the common moment table -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Poles Residue
open Seventeen (edge primitive_gaps reduce_level outside Sample Moments)

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

variable {W : Plane K} {M : ℕ → ℕ → K} {v u c d : K}

theorem Column.pole [CharZero K] [IsAlgClosed K]
    (g : Sample m P Q a b i j G v) (h : Column m 4 P Q R H J)
    (hp : Level (dir b a) P (2*m)) (hb : 0 < b) (ha : 16*b ≤ 2*m*a) (hu : a ≤ 2*b)
    (hi : i ≤ 10) (hj : j ≤ 14) (hv : v ≠ 0) :
    ∃ z k, WeightedPole (outside m P a b) G (2*m*a-16*b)
      (((j:ℤ)+1)*a-((i:ℤ)-8)*b) z k := by
  obtain ⟨A,S,hs,hG,hg,rfl,rfl⟩ := g
  have hm := h.multiple
  let u := 4*b-a
  let d := (j+m+1)*4-i
  let l := b*d+u*(2*m-1-j)
  have h₁ : i+d+(2*m-1)*4 = (j+3*m)*4 := by unfold d; omega
  have h₂ : l+u*j = b*d+u*(2*m-1) := by
    unfold l
    rw [Nat.mul_sub u (2*m-1) j]
    have := Nat.mul_le_mul_left u (show j ≤ (2*m-1) by omega)
    omega
  have hu : u+a = b*4 := by unfold u; omega
  have he' : b*(8*m-16) = u*(2*m)+(2*m*a-16*b) := by
    rw [Nat.mul_sub,show b*(8*m) = u*(2*m)+2*m*a by rw [mul_comm u,← mul_add,hu]; ring,
      Nat.mul_comm b 16]
    omega
  have hp' := h.table.weighted_pole hs h.source (by decide) (L := 8*m-16) (H := 12*m-24)
    (by omega) (by omega) (by omega) hG hg hp hb hu
    (by omega) h₁ h₂ (by omega) (by omega)
    (k := 2*m*a-16*b) (by omega) hv
  have he : (↑(2*m*a-16*b:ℕ):ℤ)+l-↑(b*(12*m-24):ℕ) =
      ((j:ℤ)+1)*a-((i:ℤ)-8)*b := by
    unfold l d u
    simp only [Nat.cast_sub (by omega : 16*b ≤ 2*m*a),Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (by omega : i ≤ (j+m+1)*4),Nat.cast_sub (by omega : a ≤ 4*b),
      Nat.cast_sub (by omega : j ≤ (2*m-1)),Nat.cast_sub (by omega : 1 ≤ 2*m),
      Nat.cast_sub (by omega : 24 ≤ 12*m),Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [he] at hp'
  exact hp'

abbrev Hit (m : ℕ) (P G : Plane K) (a b : ℕ) (t : ℤ) (z : K) (k : ℕ) :=
  WeightedPole (outside m P a b) G (2*m*a-16*b) t z k

theorem Frame.hit {t : ℤ} (r : Frame m P a b) (h : Hit m P G a b t z k) :
    (edge m P a b).rootMultiplicity z = k ∧ 8 ∣ k ∧ k ≤ (2*m) := by
  have he := h.order
  rw [r.border_eq] at he
  rw [← he]
  exact ⟨rfl,r.step _,(order_le_degree _ _).trans_eq r.degree⟩

variable [CharZero K] [IsAlgClosed K]

theorem Column.vanish (g : Sample m P Q a b i j G v) (h : Column m 4 P Q R H J)
    (hp : Level (dir b a) P (2*m)) (hb : 0 < b) (ha : 16*b ≤ 2*m*a) (hu : a ≤ 2*b)
    (hi : i ≤ 10) (hj : j ≤ 14) {t : ℤ} (ht : ((j:ℤ)+1)*a-((i:ℤ)-8)*b = t)
    (kill : ∀ z k, Hit m P G a b t z k → False) : v = 0 := by
  by_contra hn
  obtain ⟨z,k,hz⟩ := h.pole g hp hb ha hu hi hj hn
  rw [ht] at hz
  exact kill z k hz

end J2.TwentyThree
