module

public import J2.Fourteen360.PoleJets
public import J2.Fourteen360.Freedom

/-! # The normalized geometric constraints before finite elimination -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

variable {b e : K}

theorem Inverted.divisible [CharZero K] (h : Inverted 3 P δ A) (hb : b ≠ 0)
    (hs : Support 3 (src b δ (output 3 A))) :
    (X+C b)^2 ∣ triple (terminal 3 (src b δ (output 3 A))) := by
  have hc : IsCoprime X (X+C b) := by
    simpa only [map_zero,sub_zero] using coprime_linear (v := X+C b) (z := (0:K)) (by simp [hb])
  apply hc.symm.pow.dvd_of_dvd_mul_left (y := X^48)
  rw [← hs.terminal_moments.2,(src_moments h.vertical b δ).2]
  obtain ⟨U,hu⟩ := h.triple_dvd
  rw [hu,mul_comp,pow_comp,X_comp]
  exact dvd_mul_right _ _

private theorem normalize {f : Polynomial K} (hf : f.natDegree ≤ 6) (hb : b ≠ 0)
    (hv : (X+C b)^2 ∣ f) :
    ∃ U : Polynomial K, U.natDegree ≤ 4 ∧ f = (1+C b⁻¹*X)^2 * U := by
  obtain ⟨V,rfl⟩ := hv
  have hl : V.natDegree ≤ 4 := by
    by_cases hz : V = 0
    · simp [hz]
    rw [natDegree_mul (pow_ne_zero _ (X_add_C_ne_zero _)) hz,
      natDegree_pow,natDegree_X_add_C] at hf
    omega
  refine ⟨C (b^2)*V,(natDegree_C_mul_le ..).trans hl,?_⟩
  rw [map_pow,← mul_assoc,← mul_pow,show (1+C b⁻¹*X)*C b = X+C b by
    rw [add_mul,one_mul,mul_right_comm,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul,add_comm]]

structure Raw (P Q : Plane K) (b e J : K) : Prop where
  first : Terminal 3 P
  second : Terminal 5 Q
  free : entry Q 6 6 = 0
  unit : b ≠ 0
  jn : J ≠ 0
  equation : bracket b P Q = target b e J
  degree : (pair P).natDegree ≤ 4
  factor : ∃ U : Polynomial K, U.natDegree ≤ 4 ∧ triple P = (1+C b⁻¹*X)^2 * U

theorem raw [CharZero K] [IsAlgClosed K] {H : Plane K} {z : K}
    (h : Routed P Q H z 3 5 56 16 56 16 4 1 8 3 14 ⟨56,8,[]⟩) :
    ∃ M N b e J, Raw (K := K) M N b e J := by
  obtain ⟨U,V,T,J,β,d,c,g,hc,hu,hv,he,hf,ht⟩ := frame h.toBranch
  obtain ⟨A,hA⟩ := inverted (n := 3) hu
  obtain ⟨B,hB⟩ := inverted (n := 5) hv
  have hx := hA.support hc he ht.first
  have hy := hB.support hc hf ht.second
  have hn := pow_ne_zero 2 hc
  obtain ⟨N,hN,hj,hz⟩ := remove_extra hx.terminal hy.terminal
    (hA.target hB g.data.equation hx hy) hn
  obtain ⟨_,_,_,hl⟩ := g.light
  obtain ⟨hd,hw⟩ := hA.terminal_degree g.nz hl hx
  exact ⟨_,N,_,_,_,hx.terminal,hN,hz,hn,g.data.jn,hj,hd,normalize hw hn (hA.divisible hn hx)⟩

end J2.Fourteen360
