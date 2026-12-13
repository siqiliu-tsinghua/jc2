module

public import J2.Poles.Angle
public import J2.NinetyNine.EightTerminal
public import J2.Poles.Forced

/-! # Gaps in the terminal remainder of a quadratic-cubic pair -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {v : K}
  {D c k m n i N a b d l : ℕ}

theorem Residue.Value.leading_support (h : Value P Q m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (he : b*i+a*(m-1) = a*n) (hn : a*m+(a*n+1) ≤ b*N)
    (hd : (initialCol P a b m).natDegree = m) :
    ∃ R : Polynomial K, R.degree < m ∧ R.coeff (m-1) = v*(initialCol P a b m).coeff m ∧
      initialCol P a b m ∣ initialCol Q a b n - R ∧
      ∀ j, ¬ a*n ≡ a*j [MOD b] → R.coeff j = 0 := by
  obtain ⟨B,T,hT,hb',ht⟩ := h
  have hw := hT.zoom hm hb' ha hb hp hn
  have hne : initialCol P a b m ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  obtain ⟨R,u,hu,_,hr,h₁,h₂⟩ := hw.lead_coeff (Nat.lt_succ_self _) hd hne
    (by rw [mul_zero,sub_zero] : _-_*0 = x K^(a*n)*_)
  refine ⟨R,hr,?_,h₂,fun j hj => ?_⟩
  · rw [h₁,← he,entry_zoom a hb,ht,hu]; rfl
  rw [h₁,entry_zoom_zero _ hb hj,zero_mul]

theorem Chart.no_sparse_gap [CharZero K] (h : Chart P Q 2 3 D c k)
    (t : Tie P Q 2 3 k a b) (hd : b*D = a*k+d) (hd' : 0 < d)
    (he : b*((2+3)*D-c)+a = a*(2*k+3*k))
    (hm : 4 ≤ k) (hu : k ≤ 2*l) (hl : 3*l < 2*k)
    (hj : ∀ j : ℕ, k+l < j → j < 2*k-1 → ¬ a*(3*k) ≡ a*j [MOD b])
    (hi : b*i+a*(2*k-1) = a*(3*k)) (hN : a*(2*k)+(a*(3*k)+1) ≤ b*N)
    (hv : Value P Q (2*k) N i 0) : False := by
  obtain ⟨J,hJ,eq⟩ := h.equation
  have ha := h.first.column_degree t.ap t.bp t.first
  have hb := h.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,hv,hdiv,hs⟩ := hv.leading_support (by omega) t.ap t.bp t.first t.second hi hN ha
  have ht : R.natDegree ≤ k+l := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj'
    rcases lt_trichotomy j (2*k-1) with hm|rfl|hm
    · exact hs j (hj j hj' hm)
    · exact hv.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero R (2*k)).mp hr j (by omega)
  have hz := t.end_eqn eq hd hd' he
  have hn := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr t.bp.ne') hJ)
    (Nat.cast_ne_zero.mpr hd'.ne')
  apply NinetyNine.Eight.no_short_bound hm hu hl ha hb hn _ ht hdiv
  simp only [Nat.cast_ofNat] at hz
  rw [mul_right_comm 3]
  exact hz

end J2
