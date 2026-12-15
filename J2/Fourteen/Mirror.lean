module

public import J2.Fourteen.Layout

/-! # The common splitting of the two separated marks -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial IsLocalRing Good LogBlock

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

section
variable {L : Type*} [Field L]

theorem mirror_pow (m : ℕ) : reflect m ((1+X:L[X])^m) = (X+C 1)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,reflect_one,pow_zero]
  | succ m ih =>
    have hd : (1+X:L[X]).natDegree ≤ 1 := by compute_degree!
    rw [pow_succ,reflect_mul _ _ (show ((1+X:L[X])^m).natDegree ≤ m by simp) hd,ih,reflect_add,
      reflect_one_X,reflect_one,map_one,pow_one,pow_succ]

theorem mirror_primary (hi : i+m = 6) (u : L) :
    reflect 11 ((1+X)^m*bar u) = X^i*((X+C 1)^m*(X^5+C u)) := by
  have hm : ((1+X:L[X])^m).natDegree ≤ m := by
    simp
  rw [show 11 = i+(m+5) by omega,← one_mul ((1+X)^m*bar u),
    reflect_mul _ _ (F:=i) (by simp)
      (natDegree_mul_le.trans (Nat.add_le_add hm (bar_le _))),
    reflect_one,reflect_mul _ _ hm (bar_le _),mirror_pow,bar,reflect_add,reflect_one,
    reflect_C_mul_X_pow,revAt_le le_rfl,Nat.sub_self,pow_zero,mul_one]

theorem mirror_other [CharP L 5] (hj : j+5*n = 14) :
    reflect 14 ((bar (1:L))^n) = X^j*(X+C 1)^(5*n) := by
  have hb : (bar (1:L))^n = (1+X)^(5*n) := by
    rw [pow_mul,add_pow_char _ _ 5,one_pow,bar,map_one,one_mul]
  have hd : ((1+X:L[X])^(5*n)).natDegree ≤ 5*n := by
    simp
  rw [hb,← hj,← one_mul ((1+X)^(5*n)),reflect_mul _ _ (by simp) hd,reflect_one,mirror_pow]

theorem move_origin (hi : i+m = 6) :
    reflect 11 ((1+X:L[X])^m*bar 0) = X^(i+5)*(X+C 1)^m := by
  rw [mirror_primary hi,map_zero,add_zero,pow_add,mul_assoc,mul_comm ((X+C 1)^m)]

end

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem Setup.separate (s : Setup O) (hf : s.f.map red = (1+X)^m*bar t) (ht : t ≠ 0)
    (ht' : t ≠ 1) (hg : s.g.map red = bar 1^n) (hi : i+m = 6) (hj : j+5*n = 14) :
    ∃ P Q V : O[X], s.F = P*(Q*V) ∧ Fixed i j (5*s.u) P ∧
      Moving m (5*n) (5*s.u) Q ∧ Pure t (5*s.u) V := by
  have h : Piece 1 (X^i*((X+C 1)^m*(X^5+C t))) (X^j*(X+C 1)^(5*n)) (5*s.u) s.F :=
    ⟨s.G,1,by rw [F,← reflect_map,hf,mirror_primary hi],
      by rw [G,← reflect_map,hg,mirror_other hj],s.block⟩
  obtain ⟨P,A,hp,hP,hA⟩ := h.origin (((monic_X_add_C _).pow _).mul
    (monic_X_pow_add_C _ (by decide))) ((monic_X_add_C _).pow _) (by simpa using ht) (by simp)
  obtain ⟨Q,V,hq,hQ,hV⟩ := hA.off ht'
  exact ⟨P,Q,V,by rw [hp,hq],hP,hQ,hV⟩

theorem Setup.third_zero (s : Setup O) (hf : s.f.map red = (1+X)^3*bar 0) :
    ∃ P Q : O[X], s.F = P*Q ∧ Fixed 8 4 (5*s.u) P ∧ Moving 3 10 (5*s.u) Q := by
  have hs := s.stem.map red
  rw [hf] at hs
  have h : Piece 1 (X^8*(X+C 1)^3) (X^4*(X+C 1)^10) (5*s.u) s.F := by
    refine ⟨s.G,1,?_,?_,s.block⟩
    · rw [F,← reflect_map,hf]
      exact move_origin (by decide : 3+3 = 6)
    rw [G,← reflect_map,hs.third.1]
    exact mirror_other (by decide : 4+5*2 = 14)
  exact h.origin ((monic_X_add_C _).pow _) ((monic_X_add_C _).pow _) (by simp) (by simp)

theorem Setup.second_one (s : Setup O) (hf : s.f.map red = (1+X)^4*bar 1) :
    ∃ P Q : O[X], s.F = P*Q ∧ Fixed 2 9 (5*s.u) P ∧ Moving 9 5 (5*s.u) Q := by
  have hs := s.stem.map red
  rw [hf] at hs
  have h : Piece 1 (X^2*(X+C 1)^9) (X^9*(X+C 1)^5) (5*s.u) s.F := by
    refine ⟨s.G,1,?_,?_,s.block⟩
    · rw [F,← reflect_map,hf,mirror_primary (by decide : 2+4 = 6),
        show (X+C (1:E))^9 = (X+C 1)^4*(X+C 1)^5 by ring,add_pow_char _ _ 5,map_one,one_pow]
    rw [G,← reflect_map,hs.second.1]
    simpa using (mirror_other (L:=E) (by decide : 9+5*1 = 14))
  exact h.origin ((monic_X_add_C _).pow _) ((monic_X_add_C _).pow _) (by simp) (by simp)

theorem Setup.first_zero (s : Setup O) (hf : s.f.map red = sparse 1 0) :
    ∃ P Q : O[X], s.F = P*Q ∧ Fixed 6 14 (5*s.u) P ∧ Pure 1 (5*s.u) Q := by
  have hs := s.stem.map red
  rw [hf] at hs
  have h : Piece 1 (X^6*(X^5+C 1)) (X^14*1) (5*s.u) s.F := by
    refine ⟨s.G,1,?_,?_,s.block⟩
    · rw [F,← reflect_map,hf,sparse,map_zero,zero_mul,add_zero,reflect_add,reflect_one,
        reflect_C_mul_X_pow,revAt_le (by decide),map_one]
      norm_num
      ring
    rw [G,← reflect_map,hs.first.1,reflect_one,mul_one]
  exact h.origin (monic_X_pow_add_C _ (by decide)) monic_one (by simp) (by simp)

end J2.Fourteen
