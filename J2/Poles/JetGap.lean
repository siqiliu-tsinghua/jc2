module

public import J2.GD.JetNonzero
public import J2.GD.TerminalValue
public import J2.Poles.Angle

/-! # Reading a terminal jet on a chart with arbitrary leading coefficients -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial GD Residue

universe u
variable {K : Type u} [Field K] [CharZero K] {P Q : Plane K} {A B R : K[X]}
    {r s k a b D c δ q i N m n p d e : ℕ}

/-- A raw child chart only supplies the two leading coefficients separately. -/
theorem Chart.monic_end (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (hδ : b*D = a*k+δ) (hp : 0 < δ) (he : b*((r+s)*D-c)+a = a*(r*k+s*k))
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) :
    ∃ L : K, L ≠ 0 ∧ EndForm r s k b (unitLeading (initialCol P a b (r*k)))
      (unitLeading (initialCol Q a b (s*k))) 1 L := by
  obtain ⟨J,hJ,hj⟩ := h.equation
  have hu := t.end_eqn hj hδ hp he
  let A := initialCol P a b (r*k)
  let B := initialCol Q a b (s*k)
  have ha : A.natDegree = r*k := h.first.column_degree t.ap t.bp t.first
  have hb : B.natDegree = s*k := h.second.column_degree t.ap t.bp t.second
  have hn : A ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at ha
    exact (Nat.mul_pos hr hk).ne ha
  have hn' : B ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hb
    exact (Nat.mul_pos hs hk).ne hb
  have hL := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr t.bp.ne') hJ)
    (Nat.cast_ne_zero.mpr hp.ne' : (δ:K) ≠ 0)
  have h₁ := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
  have h₂ := inv_ne_zero (leadingCoeff_ne_zero.mpr hn')
  refine ⟨_,mul_ne_zero (mul_ne_zero hL h₁) h₂,(unit_degree hn).trans ha,
    (unit_degree hn').trans hb,?_,?_,?_,?_,?_⟩
  · change (unitLeading A).coeff (r*k) = _
    rw [← (unit_degree hn).trans ha,(unit_monic hn).coeff_natDegree,one_pow]
  · change (unitLeading B).coeff (s*k) = _
    rw [← (unit_degree hn').trans hb,(unit_monic hn').coeff_natDegree,one_pow]
  · intro i hi hw
    rw [unitLeading,coeff_mul_C,t.first.initial_gap t.coprime hi hw,zero_mul]
  · intro i hi hw
    rw [unitLeading,coeff_mul_C,t.second.initial_gap t.coprime hi hw,zero_mul]
  · rw [unitLeading,unitLeading,derivative_mul,derivative_mul,derivative_C,derivative_C,
      map_mul,map_mul]
    dsimp only [A,B] at *
    linear_combination C (initialCol P a b (r*k)).leadingCoeff⁻¹ *
      C (initialCol Q a b (s*k)).leadingCoeff⁻¹ * hu

omit [CharZero K] in
theorem GD.unit_remainder (ha : A ≠ 0) (hb : B ≠ 0) (hd : R.degree < ↑m)
    (hr : R.coeff (m-1) = 0) (hv : A ∣ B-R) :
    ∃ T : K[X], T.degree < ↑m ∧ T.coeff (m-1) = 0 ∧ unitLeading A ∣ unitLeading B-T := by
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₁ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha)
  have h₂ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hb)
  refine ⟨R*C b,by rw [degree_mul_C h₂]; exact hd,by rw [coeff_mul_C,hr,zero_mul],?_⟩
  obtain ⟨S,hS⟩ := hv
  have hu : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₁,map_one]
  refine ⟨C a⁻¹*S*C b,?_⟩
  change B*C b-R*C b = A*C a*(C a⁻¹*S*C b)
  linear_combination C b*hS - A*S*C b*hu

theorem Chart.jet_gap [IsAlgClosed K] (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (test : JetNonzero.{u} p s r m n e d)
    (hδ : b*D = a*k+δ) (hp : 0 < δ) (he : b*((r+s)*D-c)+a = a*(r*k+s*k))
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (hq : b*(m+n)+1 = r*k+s*k) (hm : r*k < (m+1)*b) (hn : s*k < (n+1)*b)
    (hd : 0 < d) (hl : d < m+n) (h₁ : s = r+e) (h₂ : r*k+b*d = s*k+1)
    (h₃ : Nat.Prime p) (h₄ : max (s*m) (r*n) < p) (h₅ : r < p) (h₆ : d+1 ≤ p)
    (hi : b*i+a*(r*k-1) = a*(s*k)) (hN : a*(r*k)+(a*(s*k)+1) ≤ b*N)
    (hv : Value P Q (r*k) N i 0) : False := by
  obtain ⟨J,hJ,he'⟩ := h.monic_end t hδ hp he hr hs hk
  obtain ⟨f,g,hf⟩ := he'.compress hJ hr hk t.bp hq
  obtain ⟨l,hl',hd'⟩ := jet_truncate e hr (Nat.succ_pos d) hf.jet.base
  have hh := hf.jet_nonzero hm hn rfl (hd.trans hl) hs h₃ h₄ h₅ h₆ hl' hd' test
  have ha : (initialCol P a b (r*k)).natDegree = r*k := h.first.column_degree t.ap t.bp t.first
  have hb : (initialCol Q a b (s*k)).natDegree = s*k := h.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hR,hc,hdiv⟩ := hv.leading (Nat.mul_pos hr hk) t.ap t.bp t.first t.second hi hN ha
  rw [zero_mul] at hc
  obtain ⟨T,hT,ht,hU⟩ := GD.unit_remainder
    (by intro hz; rw [hz,natDegree_zero] at ha; exact (Nat.mul_pos hr hk).ne ha)
    (by intro hz; rw [hz,natDegree_zero] at hb; exact (Nat.mul_pos hs hk).ne hb) hR hc hdiv
  have hx := hf.coefficient (j := 1) (p := 1) (w := 0) (v := 0) (R := T)
    (by decide) hd hl (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) hl'
  simp [hh] at hx

end J2
