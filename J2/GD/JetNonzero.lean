module

public import J2.GD.Swapped
public import J2.GD.Jet.Truncate
public import J2.Good.Specialize
public import J2.Check.Jet
public import J2.Check.Saturate

/-! # Transferring fractional-power nonvanishing tests through good reduction -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial IsLocalRing

universe u

/-- Test several coefficients together on every reduced pair of the specified degrees. -/
def JetSome (p s r m n e d : ℕ) (I : List ℕ) : Prop :=
  ∀ {E : Type u} [Field E] [CharP E p] {F G U : Polynomial E},
    Good.Segment s r (m+n) F G → Good.Segment e r (d+1) F U →
    F.natDegree = m → G.natDegree = n → (∀ i ∈ I, U.coeff i = 0) → False

/-- Test one coefficient on every reduced pair of the specified degrees. -/
def JetNonzero (p s r m n e d : ℕ) : Prop :=
  ∀ {E : Type u} [Field E] [CharP E p] {F G U : Polynomial E},
    Good.Segment s r (m+n) F G → Good.Segment e r (d+1) F U →
    F.natDegree = m → G.natDegree = n → U.coeff d ≠ 0

open Check in
theorem JetSome.of_test {p s r m n e d : ℕ} {I : List ℕ} {label : ℕ → ℕ} {g l : ℕ → Check.Sum}
    (hr : 0 < r) (hp : r < p) (hg : m+n ≤ p) (hd : d+1 ≤ p)
    (hI : ∀ i ∈ I, i ≤ d)
    (encode : ∀ {E : Type u} [Field E] (F : Polynomial E), F.coeff 0 = 1 → F.natDegree = m →
      ∃ σ : ℕ → E, ∀ i, value σ (label i) = F.coeff i)
    (hg₀ : g 0 = [(1,1)]) (hl₀ : l 0 = [(1,1)])
    (ht : jetTest p s r (m+n) label g = true) (hu : jetTest p e r (d+1) label l = true)
    (missing : ∀ {E : Type u} [Field E] [CharP E p] {σ : ℕ → E}, value σ (label m) ≠ 0 →
      Zeroes σ (((List.range' (n+1) (m-1)).map g) ++ I.map l) → False) :
    JetSome.{u} p s r m n e d I := by
  intro E _ _ F G U h₁ h₂ hf hg' hz
  obtain ⟨σ,hσ⟩ := encode F h₁.f0 hf
  apply missing (σ := σ)
  · rw [hσ,← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (Good.ne_zero h₁.f0)
  intro a ha
  rw [List.mem_append,List.mem_map,List.mem_map (f := l)] at ha
  rcases ha with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · rw [List.mem_range'] at hi
    rw [eval_jet h₁ hr hp hg hσ hg₀ ht i (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [eval_jet h₂ hr hp hd hσ hl₀ hu i (Nat.lt_succ_of_le (hI i hi)),hz i hi]

open Check in
theorem JetNonzero.of_test {p s r m n e d : ℕ} {label : ℕ → ℕ} {g l : ℕ → Check.Sum}
    (hr : 0 < r) (hp : r < p) (hg : m+n ≤ p) (hd : d+1 ≤ p)
    (encode : ∀ {E : Type u} [Field E] (F : Polynomial E), F.coeff 0 = 1 → F.natDegree = m →
      ∃ σ : ℕ → E, ∀ i, value σ (label i) = F.coeff i)
    (hg₀ : g 0 = [(1,1)]) (hl₀ : l 0 = [(1,1)])
    (ht : jetTest p s r (m+n) label g = true) (hu : jetTest p e r (d+1) label l = true)
    (missing : ∀ {E : Type u} [Field E] [CharP E p] {σ : ℕ → E}, value σ (label m) ≠ 0 →
      Zeroes σ (((List.range' (n+1) (m-1)).map g) ++ [l d]) → False) :
    JetNonzero.{u} p s r m n e d := by
  intro E _ _ F G U h₁ h₂ hf hg' hz
  refine JetSome.of_test hr hp hg hd (I := [d]) (by simp) encode hg₀ hl₀ ht hu
    missing h₁ h₂ hf hg' ?_
  simpa using hz

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {A B f g l : Polynomial K} {z J : K} {r s k b q m n p d e : ℕ}

theorem Terminal.jet_some {I : List ℕ} (h : Terminal r s k b q A B f g z J)
    (hm : r*k < (m+1)*b) (hn : s*k < (n+1)*b)
    (hq : m+n = q) (hd : 0 < q) (hs : 0 < s)
    (hp : Nat.Prime p) (hb : max (s*m) (r*n) < p) (hr : r < p) (ht : d+1 ≤ p)
    (hl : Jet e r (d+1) f l) (hl' : l.natDegree < d+1)
    (test : JetSome.{u} p s r m n e d I) (hz : ∀ i ∈ I, l.coeff i = 0) : False := by
  obtain ⟨c,hc,he⟩ := h.bracket
  have hw := theta_le s r f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hw
  have hf : f.natDegree ≤ m :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (h.small.low.trans_lt hm))
  have hg : g.natDegree ≤ n :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (h.large.low.trans_lt hn))
  have df : f.natDegree = m := by omega
  have dg : g.natDegree = n := by omega
  obtain ⟨D,hD⟩ := Good.over_prime K hp
  let E := AlgebraicClosure (ResidueField D)
  let φ := (algebraMap (ResidueField D) E).comp (residue D)
  obtain ⟨a,F,G,U,_,_,_,hU,dF,dG,_,h₁,h₂⟩ :=
    Good.specialize (p := p) φ hs h.rp h.small.base h.large.base hc he
      (by omega) hd (by rwa [df,dg]) hl hl' hr ht
  have ha := test (F := F.map φ) (G := G.map φ) (by rwa [hq]) h₂ (dF.trans df) (dG.trans dg)
  apply ha
  intro i hi
  have hu : U.coeff i = 0 := by
    apply D.subtype_injective
    rw [← coeff_map,hU,Good.coeff_dilate,hz i hi,zero_mul,map_zero]
  rw [coeff_map,hu,map_zero]

theorem Terminal.jet_nonzero (h : Terminal r s k b q A B f g z J)
    (hm : r*k < (m+1)*b) (hn : s*k < (n+1)*b)
    (hq : m+n = q) (hd : 0 < q) (hs : 0 < s)
    (hp : Nat.Prime p) (hb : max (s*m) (r*n) < p) (hr : r < p) (ht : d+1 ≤ p)
    (hl : Jet e r (d+1) f l) (hl' : l.natDegree < d+1)
    (test : JetNonzero.{u} p s r m n e d) : l.coeff d ≠ 0 := by
  intro hz
  refine h.jet_some hm hn hq hd hs hp hb hr ht hl hl' (I := [d]) ?_ (by simpa)
  intro E _ _ F G U h₁ h₂ hf hg hz
  exact test h₁ h₂ hf hg (hz d (by simp))

theorem Terminal.swapped_nonzero {P : Polynomial K} {i j : ℕ}
    (h : Terminal r s k b q A B f g z J) (test : JetNonzero.{u} p s r m n e d)
    (hm : r*k < (m+1)*b) (hn : s*k < (n+1)*b)
    (hq : m+n = q) (hs : 0 < s) (hp : Nat.Prime p)
    (hb : max (s*m) (r*n) < p) (hr : r < p) (ht : d+1 ≤ p)
    (hj : 0 < j) (hd : 0 < d) (hi : d < q) (he : r*i = s*j+e)
    (hw : j*(s*k)+b*d = i*(r*k)+1)
    (hP : P.degree < ↑(j*(s*k):ℕ)) (hdiv : B^j ∣ A^i-P) :
    P.coeff (j*(s*k)-1) ≠ 0 := by
  obtain ⟨l,hl,hl'⟩ := jet_truncate e h.rp (Nat.succ_pos d) h.jet.base
  have hv := h.jet_nonzero hm hn hq (hd.trans hi) hs hp hb hr ht hl hl' test
  rw [← h.swapped_coeff hs hj hd hi he hw hP hdiv hl]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h.unit)) hv

end J2.GD
