module

public import J2.ThreeEightyNine.EightSplit
public import J2.Minors.Short

/-! # Multiplicity bounds away from the origin at the first split -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {z w u J : K} {f : K[X]} {p i k l n : ℕ} {W : Weight}

namespace Split

theorem cap (s : Split P p n) (h : Board P Q R f J) (hz : z ≠ 0) :
    (faceCol (dir p 1) 66 P).rootMultiplicity z ≤ 6*n := by
  have hp := s.pos
  have hx : 0 < dir p 1 0 := by simpa
  have ht : Top (dir p 1) P 66 :=
    top_of_mem (by simpa [Level] using s.level) h.orders.2.vertex (by simp [wt_idx])
  have hg := reduced_gaps (P := P) (A := 66) (Nat.coprime_one_left p)
    (by decide : (0:ℤ) < 1) (show dir p 1 0 = 1*↑p by simp)
    (show dir p 1 1 = 1*↑(1:ℕ) by simp)
  have hd := s.level.faceCol_degree h.orders.2.vertex hx (by simp)
  have hb := hg.mass (ht.faceCol_ne hx.ne') hz
  norm_num at hd
  have ho := s.order
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm p 6 n]
  omega

/-- In the largest step-two split there is a nonzero integral pole of
multiplicity eighteen, so no other orbit can use up all thirty positions. -/
theorem double (s : Split P 2 5) (h : Board P Q R f J) (hz : z ≠ 0) :
    (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z ≤ 18 := by
  have ho : (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity 0 = 6 := by have := s.order; omega
  have hn : ¬ ∃ x : K, PureRow (dir ↑(2:ℕ) 1) P 66 x := by
    rintro ⟨x,c,hc,he⟩
    simp only [dir_one,mul_one,Nat.cast_ofNat] at he
    have hm : (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity x = 66 := by
      erw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
        (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_C,zero_add,
        rootMultiplicity_X_sub_C_pow]
    by_cases hh : x = 0
    · subst x; omega
    have := s.cap h hh
    omega
  obtain ⟨_,a,ha,hd⟩ := outer_pole (c := 2) h.equation h.jn rfl h.orders.2.vertex
    (by decide) (by decide) (by decide) (by decide) (by decide) s.level hn
  norm_num only [dir_zero,dir_one,mul_one,Nat.cast_ofNat,show (2:ℤ)*6 = 12 by decide] at ha hd
  change 0 < (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity a at ha
  change (54:ℤ) ∣ 3*↑((faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity a) at hd
  have ha' : a ≠ 0 := by intro he; subst a; omega
  have hx := s.cap h ha'
  have hu : (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity a = 18 := by omega
  have ht : Top (dir ↑(2:ℕ) 1) P 66 :=
    top_of_mem (by simpa [Level] using s.level) h.orders.2.vertex (by simp [wt_idx])
  obtain ⟨T,hT⟩ := face_orbits (p := 2) (by decide) ht
  have hdeg := s.level.faceCol_degree h.orders.2.vertex (by decide) (by decide)
  simp only [dir_one,mul_one,Nat.cast_ofNat] at hdeg
  have htotal := hT.total
  erw [ho,hdeg] at htotal
  rw [hT.order ha'] at hu
  rw [hT.order hz]
  by_cases he : z^2 = a^2
  · rw [he,hu]
  have := Cover.two_orders hT.ne he
  omega

theorem light (s : Split P p n) (h : Board P Q R f J) (hn : n ≠ 1) (hz : z ≠ 0) :
    2*(faceCol (dir p 1) 66 P).rootMultiplicity z < 66-6*p := by
  have hh := s.cap h hz
  rcases s.cases with he|⟨rfl,hl⟩|⟨hp,rfl⟩
  · contradiction
  · by_cases he : n = 5
    · subst n; have := s.double h hz; omega
    omega
  omega

end Split

end J2.ThreeEightyNine.Eights
