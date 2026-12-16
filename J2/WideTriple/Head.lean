module

public import J2.Direct.Slots
public import J2.Check.ProjectRows
public import J2.Good.Polynomial

/-! # Integral leading terms for the direct triple family -/

@[expose] public section
noncomputable section
namespace J2.WideTriple
open Check Good IsLocalRing Direct Polynomial

variable {K : Type*} [Field K] {σ : ℕ → K} {O : ValuationSubring K}
    {k p m : ℕ} {g c d e : K} {u : ResidueField O}

/-- The four leading equations in the normalization with leading term
    of the coefficient of x equal to one. -/
structure Head (k : ℕ) (g c d e : K) : Prop where
  angle : 12*(2*k+1)^2*g^2 - 12*(2*k+1)*(k+1)*g + (k+1)*(3*k+2) = 0
  first : (2*k)*c = 3*k+2
  second : (4*k+1)*d = 3*(2*k+1)*g + (k+1)*c
  third : (6*k+2)*e = 2*(2*k+1)*c*g - k*d

def tips (k : ℕ) := [label (32+(2*k+1)),label (64+(k+1)),
    label (96+(2*k+1)),label (128+(3*k+1))]

def Leading (k : ℕ) (σ : ℕ → K) := Head k (value σ (label (32+(2*k+1))))
  (value σ (label (64+(k+1)))) (value σ (label (96+(2*k+1)))) (value σ (label (128+(3*k+1))))

theorem Head.integral [CharP (ResidueField O) p] (h : Head k g c d e) (hg : Red O g u)
    (hp : ¬ p ∣ 2*k) (hq : ¬ p ∣ 4*k+1) (hr : ¬ p ∣ 6*k+2) :
    c ∈ O ∧ d ∈ O ∧ e ∈ O := by
  have hn (n : ℕ) (ht : ¬ p ∣ n) : (n : ResidueField O) ≠ 0 := by
    rwa [Ne,CharP.cast_eq_zero_iff _ p]
  have hc := (Red.nat O (3*k+2)).divide (Red.nat O (2*k)) (hn _ hp) c
    (by push_cast; exact h.first)
  have hd := (((Red.nat O (3*(2*k+1))).mul hg).add ((Red.nat O (k+1)).mul hc)).divide
    (Red.nat O (4*k+1)) (hn _ hq) d (by push_cast; exact h.second)
  have he := ((((Red.nat O (2*(2*k+1))).mul hc).mul hg).sub ((Red.nat O k).mul hd)).divide
    (Red.nat O (6*k+2)) (hn _ hr) e (by push_cast; exact h.third)
  exact ⟨hc.mem,hd.mem,he.mem⟩

theorem Leading.integral [CharP (ResidueField O) p] (h : Leading k σ)
    (hg : Red O (value σ (label (32+(2*k+1)))) u)
    (hp : ¬ p ∣ 2*k) (hq : ¬ p ∣ 4*k+1) (hr : ¬ p ∣ 6*k+2) :
    ∀ x ∈ tips k, value σ x ∈ O := by
  have ⟨hc,hd,he⟩ := Head.integral h hg hp hq hr
  intro x hx
  simp only [tips,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact hg.mem
  · exact hc
  · exact hd
  exact he

end J2.WideTriple
