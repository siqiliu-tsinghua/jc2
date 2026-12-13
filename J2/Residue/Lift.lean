module

public import J2.Residue.Basic

/-!
# Lifting two coprime factors and the partial fraction numerators

The correction on each line is a bounded Bézout identity over K[Y].
Only the requested number of lines is used.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P B V G : Plane K} {k l N : ℕ}
  {b v : Polynomial K}

open Polynomial in
theorem solve (hk : 0 < k) (_hl : 0 < l) (hb : b.natDegree = k) (hv : v.natDegree = l)
    (hc : IsCoprime b v) {p : Polynomial K} (hp : p.degree < ↑(k+l)) :
    ∃ r h : Polynomial K, r.degree < k ∧ h.degree < l ∧ p = r*v+h*b := by
  obtain ⟨a,c,he⟩ := hc
  let r := (p*c) % b
  let h := p*a + v*((p*c)/b)
  have hb' : b ≠ 0 := by rintro rfl; simp at hb; omega
  have hr : r.natDegree < k := (natDegree_mod_lt (p*c) (by omega : b.natDegree ≠ 0)).trans_eq hb
  have he' : p = r*v+h*b := by
    dsimp only [r,h]
    linear_combination -p * he - v * EuclideanDomain.mod_add_div (p*c) b
  refine ⟨r,h,(degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hr)),?_,he'⟩
  by_cases hn : h = 0
  · simp [hn]
  have h₀ : p.natDegree < k+l := by
    by_cases hp' : p = 0
    · simp [hp']; omega
    exact (natDegree_lt_iff_degree_lt hp').mpr hp
  have h₁ := natDegree_sub_le p (r*v)
  have h₂ := natDegree_mul_le (p := r) (q := v)
  rw [show p-r*v = h*b by rw [he',add_sub_cancel_left],natDegree_mul hn hb'] at h₁
  exact (natDegree_lt_iff_degree_lt hn).mp (by omega)

theorem line (hk : 0 < k) (hl : 0 < l) (hB : MonicY B k) (hV : MonicY V l)
    (hc : IsCoprime (border B) (border V)) (hG : Low G (k+l)) :
    ∃ R S Z : Plane K, Low R k ∧ Low S l ∧ G = R*V+S*B+x K*Z := by
  obtain ⟨r,s,hr,hs,he⟩ := solve hk hl hB.border_degree hV.border_degree hc (low_border hG)
  have hd : x K ∣ G-(vertical r*V+vertical s*B) := x_dvd (by simp [he])
  obtain ⟨Z,hz⟩ := hd
  exact ⟨_,_,Z,low_vertical hr,low_vertical hs,by rw [← hz]; ring⟩

theorem lift (hk : 0 < k) (hl : 0 < l) (hp : MonicY P (k+l))
    (hb : b.Monic) (hbd : b.natDegree = k) (hv : v.Monic) (hvd : v.natDegree = l)
    (he : border P = b*v) (hc : IsCoprime b v) (hN : 1 ≤ N) :
    ∃ B V Z : Plane K, MonicY B k ∧ MonicY V l ∧ border B = b ∧ border V = v ∧
      P = B*V+x K^N*Z := by
  induction N,hN using Nat.le_induction with
  | base =>
    obtain ⟨Z,hz⟩ := x_dvd (P := P-vertical b*vertical v) (by simp [he])
    exact ⟨_,_,Z,monic_vertical hb hbd,monic_vertical hv hvd,border_vertical _,border_vertical _,
      by rw [pow_one,← hz]; ring⟩
  | succ n hn ih =>
    obtain ⟨B,V,U,hB,hV,hb',hv',hu⟩ := ih
    have hU : Low U (k+l) :=
      low_of_pad (n := n) (by rw [show x K^n*U = P-B*V by rw [hu,add_sub_cancel_left]]; exact hp.sub (hB.mul hV))
    obtain ⟨R,S,Z,hr,hs,hz⟩ := line hk hl hB hV (by rwa [hb',hv']) hU
    refine ⟨_,_,Z-x K^(n-1)*R*S,hB.add (low_pad hr n) (by omega),
      hV.add (low_pad hs n) (by omega),by simp [hb',show n ≠ 0 by omega],
      by simp [hv',show n ≠ 0 by omega],?_⟩
    have h₀ : x K^(n+1)*x K^(n-1) = x K^n*x K^n := by rw [← pow_add,← pow_add]; congr 1; omega
    rw [hu,hz]
    linear_combination R*S*h₀

theorem split_num (hk : 0 < k) (hl : 0 < l) (hB : MonicY B k) (hV : MonicY V l)
    (hc : IsCoprime (border B) (border V)) (hG : Low G (k+l)) (N : ℕ) :
    ∃ R S Z : Plane K, Low R k ∧ Low S l ∧ G = R*V+S*B+x K^N*Z := by
  induction N with
  | zero => exact ⟨0,0,G,bound_zero _ _,bound_zero _ _,by simp⟩
  | succ n ih =>
    obtain ⟨R,S,U,hr,hs,hu⟩ := ih
    have hU : Low U (k+l) := by
      apply low_of_pad (n := n)
      rw [show x K^n*U = G-(R*V+S*B) by rw [hu,add_sub_cancel_left]]
      exact hG.sub (((hr.mul hV.bound).mono (by omega)).add ((hs.mul hB.bound).mono (by omega)))
    obtain ⟨A,D,Z,ha,hd,hz⟩ := line hk hl hB hV hc hU
    exact ⟨_,_,Z,hr.add (low_pad ha n),hs.add (low_pad hd n),by rw [hu,hz,pow_succ]; ring⟩

end J2.Residue
