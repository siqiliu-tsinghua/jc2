module

public import J2.Residue.WeightedPole
public import J2.Residue.Two
public import J2.Poles.TripleFourLevel

/-! # A common exterior estimate for powers of the ordinate at triple height -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q G R : Plane K} {m n j b E F h q : ℕ}

/-- A vanishing moment with the chosen leading term. A lower coefficient
can be removed using the preceding vanishing moment. -/
def Test (P Q : Plane K) (m N i j : ℕ) : Prop :=
  ∃ (G : Plane K) (c : K), border G = X^j-C c*X^(j-1) ∧ (j = 0 → c = 0) ∧
    AtIndex P (G*Q) m N i 0

variable [CharZero K] [IsAlgClosed K]

theorem probe {c₀ : ℤ} (hc₀ : 1 ≤ c₀) (t : Table P Q R m n 1) (s : Source P Q E F c₀)
    (hc : c₀ ≤ (E:ℤ)+F) (he : 0 < E) (hm : m = 3*E) (hn : n = 3*F)
    (hq : E+q = F) (h₁ : 0 < q) (h₂ : h ≤ 2)
    (hb : 1 ≤ b) (hb' : b ≤ 3) (hp : Level (dir b 1) P m)
    (hG : Level (dir 1 1) G j) (hg : Level (dir b 1) G j)
    (ht : j+1 < b*h ∨ (b < 3 ∧ (j+1 ≤ b*h ∨
      (j+1 = b*h+1 ∧ ∀ z : K, (faceCol (dir b 1) m P).rootMultiplicity z ≤ (3-b)*E ∧
        ((faceCol (dir b 1) m P).rootMultiplicity z = (3-b)*E →
          (faceCol (dir b 1) j G).eval z = 0))))) (N : ℕ) :
    AtIndex P (G*Q) m N (q+h) 0 := by
  obtain ⟨S,g⟩ := table t.monic (by omega) (by decide : 0 < 1) t.first
    (n := j+n) (by rw [Nat.cast_add,add_mul]; exact hG.mul t.second)
  refine ⟨_,_,g.forward N,?_⟩
  by_contra hne
  let d := 2*q+j+1-h
  let l := 2*b*q+j+1+(b-1)*m-b*h
  obtain ⟨z,k,u⟩ := t.weighted_pole g s (by omega)
    (L := 2*E) (H := 2*F) (by omega) (by omega) (by omega)
    (b := b) (a := 1) hG hg hp hb (u := b-1) (by omega) (by omega)
    (d := d) (by unfold d; omega) (l := l) (by unfold d l; interval_cases b <;> omega)
    (by interval_cases b <;> norm_num <;> omega) (by interval_cases b <;> omega)
    (k := (3-b)*E) (by interval_cases b <;> omega) hne
  have ht' : (↑((3-b)*E:ℕ):ℤ)+l-↑(b*(2*F):ℕ) = (j:ℤ)+1-↑(b*h:ℕ) := by
    unfold l
    interval_cases b <;> omega
  rw [ht'] at u
  have hv := u.weight
  have hk := u.pos
  rcases ht with ht|⟨hb,ht|⟨ht,hz⟩⟩
  · exact (mul_neg_of_neg_of_pos (by omega : (j:ℤ)+1-↑(b*h:ℕ) < 0)
      (Int.natCast_pos.mpr hk)).not_ge ((Int.natCast_nonneg _).trans hv)
  · have hh : 0 < (3-b)*E := Nat.mul_pos (by omega) he
    exact (Int.natCast_pos.mpr hh).not_ge (hv.trans
      (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)))
  have hE : 0 < (3-b)*E := Nat.mul_pos (by omega) he
  have hP : Bound (dir b 1) P m := by simpa [Level] using hp
  have hG' : Bound (dir b 1) G j := by simpa [Level] using hg
  have ho := u.order
  rw [Nat.cast_one,mul_one,hP.border_reindex] at ho
  change (faceCol (dir b 1) m P).rootMultiplicity z = k at ho
  obtain ⟨hl,hh⟩ := hz z
  rw [ho] at hl hh
  have heq : (j:ℤ)+1-↑(b*h:ℕ) = 1 := by omega
  rw [heq,one_mul] at hv
  apply u.exclude_equal hE (by rw [heq,one_mul]; omega)
  rw [Nat.cast_one,mul_one,hG'.border_reindex]
  exact hh (by omega)

end J2.Residue
