module

public import J2.FourAngle.Contact

/-! # Three weighted residues contradict the octic power gap -/

@[expose] public section
noncomputable section
namespace J2.FourAngle
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A B U V W H T R S D F G P Q : Polynomial K} {a b c u L : K}

/-- The coefficient of degree seven in the remainder modulo A vanishes. -/
def Silent (A B : Polynomial K) : Prop :=
  ∃ P : Polynomial K, P.natDegree ≤ 6 ∧ A ∣ B-P

omit [CharZero K] in
theorem silent (hd : P.degree < 8) (hc : P.coeff 7 = 0) (h : A ∣ B-P) :
    Silent A B := by
  have hp : P.natDegree ≤ 7 := by
    by_cases hn : P = 0
    · simp [hn]
    rw [degree_eq_natDegree hn] at hd
    have hl : P.natDegree < 8 := by exact_mod_cast hd
    omega
  exact ⟨P,Nat.le_of_lt_succ (GD.degree_drop hp hc (by decide)),h⟩

omit [CharZero K] in
theorem Silent.scalar (h : Silent A (C a*B)) (ha : a ≠ 0) : Silent A B := by
  obtain ⟨P,hp,Q,hq⟩ := h
  refine ⟨C a⁻¹*P,(natDegree_C_mul_le ..).trans hp,C a⁻¹*Q,?_⟩
  have hc : C a⁻¹*C a = 1 := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  linear_combination C a⁻¹*hq - B*hc

omit [CharZero K] in
theorem Silent.short (h : Silent A (Q*B)) (ha : A.natDegree = 8) (hv : A ∣ B-P)
    (hp : P.natDegree ≤ 7-Q.natDegree) (hq : Q.natDegree ≤ 6) (h₀ : 0 < Q.natDegree) :
    P.natDegree ≤ 6-Q.natDegree := by
  obtain ⟨R,hr,hd⟩ := h
  have hx : A ∣ Q*P-R := by
    convert dvd_sub hd (dvd_mul_of_dvd_right hv Q) using 1
    ring
  have hy : Q*P = R := by
    by_contra hn
    have ht := natDegree_le_of_dvd hx (sub_ne_zero.mpr hn)
    have hw := natDegree_sub_le (Q*P) R
    have : (Q*P).natDegree ≤ Q.natDegree+P.natDegree := natDegree_mul_le
    omega
  by_cases hn : Q = 0
  · simp [hn] at h₀
  by_cases hm : P = 0
  · simp [hm]
  rw [← hy,natDegree_mul hn hm] at hr
  omega

theorem three [IsAlgClosed K] {n : ℕ} (h : EndForm 2 3 4 n A B u L)
    (hl : L ≠ 0) (hd : D.natDegree = 2) (hg : G.natDegree = 1)
    (h₀ : Silent A (D*B)) (h₁ : Silent A (G*(D*B))) (h₂ : Silent A (D*(D*B))) :
    False := by
  obtain ⟨P,hp,hv⟩ := h₀
  have hc := h₁.short h.da hv (by omega) (by omega) (by omega)
  exact obstruction h hl hd (h₂.short h.da hv (by omega) (by omega) (by omega) |>.trans
    (by omega)) hv

end J2.FourAngle
