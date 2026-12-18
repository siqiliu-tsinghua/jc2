module

public import J2.Orbit360.WeightedCenter

/-! # Shared angular variables for the central block -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


variable {γ δ J : K} {f : K[X]}
open scoped Classical

structure Core (E G U L A : Plane K) (J : K) : Prop where
  left : ∀ n k, 12+n < 3*k → entry E n k = 0
  right : ∀ n k, 16+n < 3*k → entry G n k = 0
  jac : ∀ n k, bracket 12 16 3 (entry E) (entry G) n k =
    if n = 0 ∧ k = 9 then J else 0
  first : Ratio E G U 4 3
  square : Ratio (E^2) (G^2) L 4 5
  inverse : Ratio G (E^2) A 4 5
  final : entry L 4 5 + 2*entry A 4 5 = 0

theorem central_ratio {p q : ℕ}
    (h : Value (P^p) (test γ δ ^ l*Q^q) (p*m) 160 i v) (hm : 0 < p*m)
    (hp : Bound (inward 1 3) P (-(m:ℤ))) (hq : Bound (inward 1 3) Q (-(n:ℤ)))
    (hr : r ≤ 4) (he : l+q*n+r = 3*i+(p*m-1))
    (hn : p*m+(l+q*n+r+i+1) ≤ 3*160) :
    ∃ L, Ratio (ang 1 3 m P^p) (ang 1 3 n Q^q) L r i ∧ entry L r i = v := by
  obtain ⟨hg,hc⟩ := test_flat γ δ l
  have hw := weighted_ratio (a := 1) (b := 3) (n := n) (d := l) (r := r)
    h hm (by decide) (by simpa using hp) (by simpa using hq) hg
      ((pow_dvd_pow _ (show r+1 ≤ 5 by omega)).trans hc) (by simpa using he) (by simpa using hn)
  simpa only [one_mul,map_one] using hw

theorem center_bounds (t : Tie P Q 3 4 4 1 3)
    (hn : Starts P (3*4)) (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) :
    let E := ang 1 3 12 P
    let G := ang 1 3 16 Q
    entry E 0 0 ≠ 0 ∧
    (∀ n k, 12+n < 3*k → entry E n k = 0) ∧
    (∀ n k, 16+n < 3*k → entry G n k = 0) ∧
    ∀ n k, bracket 12 16 3 (entry E) (entry G) n k = if n = 0 ∧ k = 9 then J else 0 := by
  have hp : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) P (-(↑(12:ℕ):ℤ)) := t.first
  have hq : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) Q (-(↑(16:ℕ):ℤ)) := t.second
  refine ⟨?_,fun n k h => not_ne_iff.mp (mt (ang_hit hp) (by omega)),
    fun n k h => not_ne_iff.mp (mt (ang_hit hq) (by omega)),?_⟩
  · rw [ang_read hp (by decide) (j := 12) (by decide),entry,← border_coeff]
    have hu := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn.ne
    rw [hn.ord] at hu
    exact hu
  simpa using angular_jac hp hq (by decide) (by decide) hj

variable [CharZero K] [IsAlgClosed K]

theorem Octic.central (h : Octic P Q f J γ δ) (g : Mixed f) :
    Tie P Q 3 4 4 1 3 ∧ Starts P (3*4) := by
  have hs := h.chart g.1 (by decide)
  simp only [center,map_zero,add_zero,subst_id] at hs
  exact ⟨TwoHundred.central_tie hs,hs.first⟩

theorem Octic.rows (h : Octic P Q f J γ δ) (g : Mixed f) {v : ℕ → K → K}
    (hv : Trace P Q f γ δ v) :
    ∃ U L A, Core (ang 1 3 12 P) (ang 1 3 16 Q) U L A J ∧
      ∀ i ≤ 2, entry U (4-i) 3 = v i 0 := by
  obtain ⟨t,hn⟩ := h.central g
  obtain ⟨he,hl,hr,hj⟩ := center_bounds t hn (J := J) h.equation
  have ht (i : ℕ) (hi : i ≤ 2) :
      ∃ U, Ratio (ang 1 3 12 P) (ang 1 3 16 Q) U (4-i) 3 ∧ entry U (4-i) 3 = v i 0 := by
    have hf := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by rw [g.1]; decide)
    have hx : Value (P^1) (test γ δ ^ i*Q^1) (1*12) 160 3 (v i 0) := by
      simpa only [g.1,center,map_zero,add_zero,subst_id,pow_one] using hv.value _ hi 0 hf
    simpa only [pow_one] using central_ratio (n := 16) (r := 4-i) hx (by decide)
      t.first t.second (by omega) (by omega) (by omega)
  obtain ⟨U,hU,h₀⟩ := ht 0 (by decide)
  obtain ⟨w,u,hw,hu,hf⟩ := h.combined g
  obtain ⟨L,hL,hL'⟩ := central_ratio (p := 2) (q := 2) (m := 12) (n := 16) (r := 4)
    hw (by decide) t.first t.second (by decide) (by decide) (by decide)
  have hu' : Value (Q^1) (test γ δ ^ 2 * P^2) (1*16) 160 5 u := by rwa [pow_one]
  obtain ⟨A,hA,hA'⟩ := central_ratio (n := 12) (r := 4) hu' (by decide)
    t.second t.first (by decide) (by decide) (by decide)
  rw [pow_one] at hA
  refine ⟨U,L,A,⟨hl,hr,hj,hU,hL,hA,by rw [hL',hA',hf]⟩,?_⟩
  intro i hi
  obtain ⟨W,hW,hw⟩ := ht i hi
  exact (hU.unique hW he (by omega) le_rfl le_rfl le_rfl).trans hw

end J2.Orbit360
