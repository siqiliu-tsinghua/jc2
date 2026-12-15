module

public import J2.Variation.Diagonal
public import J2.FivePairs.Angular

/-! # Angular normalization with the bracket source and all four initial entries -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}


open GD FivePairs
variable {v : Values K} {H p₀ l₀ e₀ d₀ t₀ : K}

/-- The common scale is retained in order to compare separate fourfold centres. -/
structure Initial (v : Values K) (H J p e d t l : K) : Prop where
  nz : H ≠ 0
  scale : l ≠ 0
  data : AngleData p e d t
  source : J = 2*H^7*l^9*(d*t)
  zero : v 0 0 = H^3
  one : v 1 0 = H^3*(3*l*p)
  two : v 2 0 = H^3*l^2*(3*p^2+e)
  three : v 3 0 = H^3*l^3*(p^3+p*e+e)

theorem Initial.rescale (h : Initial v H J p₀ e₀ d₀ t₀ l₀) {u L : K} (w : K)
    (hu : u ≠ 0) (hl : L ≠ 0) :
    Initial (change u L w v) (u*H) (u^7*L^9*J) p₀ e₀ d₀ t₀ (L*l₀) := by
  refine ⟨mul_ne_zero hu h.nz,mul_ne_zero hl h.scale,h.data,?_,?_,?_,?_,?_⟩
  · rw [h.source]; ring
  all_goals simp only [change,h.zero,h.one,h.two,h.three]; ring

variable [CharZero K]

theorem initial (hc : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3)
    (ha : (border P).coeff 12 = H^3) (hb : (border Q).coeff 16 = H^4)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) :
    ∃ p e d t l, Initial (table P) H J p e d t l := by
  let A := initialCol P 1 3 12
  let B := initialCol Q 1 3 16
  have h₁ : A.leadingCoeff = H^3 := by
    have hd : A.natDegree = 12 := hc.first.column_degree t.ap t.bp t.first
    rw [← coeff_natDegree,hd]
    exact (t.first.initial_top t.bp).trans ha
  have h₂ : B.leadingCoeff = H^4 := by
    have hd : B.natDegree = 16 := hc.second.column_degree t.ap t.bp t.second
    rw [← coeff_natDegree,hd]
    exact (t.second.initial_top t.bp).trans hb
  have hn : H ≠ 0 := by
    intro hz
    have hd : A.natDegree = 12 := hc.first.column_degree t.ap t.bp t.first
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
      (hd.trans_gt (by decide : 0 < 12))) (h₁.trans (by simp [hz]))
  have hg : B.coeff 0 = 0 := t.second.initial_gap t.coprime (by decide) (by decide)
  have he : 3*A*derivative B-4*derivative A*B = C ((3:K)*J/2) := by
    simpa using t.end_eqn (D := 2) (d := 2) hj (by decide) (by decide) (by decide)
  have hv := congrArg (fun f : K[X] => f.coeff 0) he
  simp [coeff_derivative,hg] at hv
  have hJ : J = 2*((unitLeading A).coeff 0*(unitLeading B).coeff 1)*H^7 := by
    rw [unitLeading,unitLeading,coeff_mul_C,coeff_mul_C,h₁,h₂]
    field_simp
    linear_combination -2*hv/3
  obtain ⟨p,e,d,t',l,hf,hl,hd,h₉,h₆,h₃⟩ := normalize_full (TwoHundred.angle hc t).scalars
  have hw (k : ℕ) (hk : k ≤ 3) :
      table P k 0 = H^3*(unitLeading A).coeff (baseDegree k) := by
    rw [← column t.first (show k ≤ 4 by omega) 0,line,coeffX_zero,Nat.add_zero]
    change A.coeff _ = _
    rw [unitLeading,coeff_mul_C,h₁]
    field_simp
  refine ⟨p,e,d,t',l,hn,hl,hf,?_,?_,?_,?_,?_⟩
  · rw [hJ,hd]; ring
  · simpa [table,baseDegree] using ha
  · exact (hw 1 (by decide)).trans (congrArg (H^3*·) h₉)
  · rw [hw 2 (by decide)]
    change H^3*(unitLeading A).coeff 6 = _
    rw [h₆]; ring
  rw [hw 3 (by decide)]
  change H^3*(unitLeading A).coeff 3 = _
  rw [h₃]; ring

theorem Initial.one_ne (h : Initial v H J p₀ e₀ d₀ t₀ l₀) : l₀*p₀ ≠ 0 := by
  apply mul_ne_zero h.scale
  intro hz
  have := h.data.project.1
  norm_num [FivePairs.base,hz] at this

structure End (v : Values K) (H J k : K) : Prop where
  first : ∃ p e d t l, Initial v H J p e d t l ∧ l*p = k
  rows : ∃ r a b c d, Chain v r a b c d

omit [CharZero K] in
theorem End.rescale {k : K} (h : End v H J k) {u L : K} (w : K) (hu : u ≠ 0) (hl : L ≠ 0) :
    End (change u L w v) (u*H) (u^7*L^9*J) (L*k) := by
  obtain ⟨p,e,d,t,l,hi,rfl⟩ := h.first
  obtain ⟨r,a,b,c,d',hc⟩ := h.rows
  exact ⟨⟨_,_,_,_,_,hi.rescale w hu hl,mul_assoc ..⟩,⟨_,_,_,_,_,hc.rescale u L w⟩⟩

def leading (z : K) (f : K[X]) := (f.comp (X+C z)).coeff 4

omit [CharZero K] in
theorem leading_power (ht : f.rootMultiplicity z = 4) (hp : border P = f^i) :
    (border (center z P)).coeff (i*4) = (leading z f)^i := by
  have hd := pow_rootMultiplicity_dvd f z
  rw [ht] at hd
  obtain ⟨g,hg⟩ := hd
  have he : leading z f = g.eval z := by
    rw [leading,hg,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
      ← zero_add 4,coeff_X_pow_mul _ (0+4) 0,coeff_zero_eq_eval_zero,
      eval_comp,eval_add,eval_X,eval_C,zero_add]
  rw [he]
  exact centered_top hp hg

theorem terminal (hc : Chart (center z P) (center z Q) 3 4 2 5 4)
    (t : Tie (center z P) (center z Q) 3 4 4 1 3)
    (hp : border P = f^3) (hq : border Q = f^4)
    (ht : f.rootMultiplicity z = 4) (hs : f.rootMultiplicity a = 1)
    (hd : 0 < f.natDegree) (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) (hn : J ≠ 0) :
    ∃ k : K, k ≠ 0 ∧ End (table (center z P)) (leading z f) J k := by
  obtain ⟨D,B,hd⟩ := at_center t hc.first hc.second hp hq hs hd hj hn
  have hm : localJac 6 8 (center z P) (center z Q) = MvPolynomial.C J*x K^9 := by
    rw [center,localJac_subst_y,hj]; simp [y]
  obtain ⟨p,e,d,t',l,hi⟩ := initial hc t (leading_power ht hp) (leading_power ht hq) hm
  exact ⟨l*p,hi.one_ne,⟨_,_,_,_,_,hi,rfl⟩,hd.chain t.first⟩

end J2.Variation
