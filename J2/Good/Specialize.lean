module

public import J2.Good.Survival

/-! # Simultaneous good reduction of a monomial bracket and one auxiliary jet -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Good

variable {K E : Type*} [Field K] [Field E] {f g u : Polynomial K}
  {a c : K} {m n k r q p s : ℕ} {A : ValuationSubring K} {F G : Polynomial A}

/-- The truncated Euler equation is meaningful even at primes dividing
some other exponents of the original problem. -/
structure Segment (m n q : ℕ) (f g : Polynomial K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  gap : X^q ∣ GD.theta m n f g

theorem dilate_degree (f : Polynomial K) (a : K) : (dilate a f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_dilate,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

theorem degree_reduce (φ : A →+* E) (h : F.map A.subtype = dilate a f) :
    (F.map φ).natDegree ≤ f.natDegree := by
  apply natDegree_map_le.trans
  rw [← natDegree_map_eq_of_injective A.subtype_injective,h]
  exact dilate_degree ..

theorem Segment.reduce (h : Segment m n q f g) (φ : A →+* E)
    (hf : F.map A.subtype = dilate a f) (hg : G.map A.subtype = dilate a g) :
    Segment m n q (F.map φ) (G.map φ) := by
  have hz (P : Polynomial A) (v : Polynomial K) (hv : v.coeff 0 = 1)
      (he : P.map A.subtype = dilate a v) : (P.map φ).coeff 0 = 1 := by
    have he' : P.coeff 0 = 1 := by
      apply A.subtype_injective
      rw [← coeff_map,he,coeff_dilate,hv,pow_zero,one_mul,map_one]
    rw [coeff_map,he',map_one]
  refine ⟨hz _ _ h.f0 hf,hz _ _ h.g0 hg,?_⟩
  rw [← bracket_eq,bracket_map]
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hh : (bracket m n F G).coeff i = 0 := by
    apply A.subtype_injective
    rw [← coeff_map,← bracket_map,hf,hg,bracket_dilate,coeff_dilate,bracket_eq,
      X_pow_dvd_iff.mp h.gap i hi,zero_mul,map_zero]
  rw [coeff_map,hh,map_zero]

theorem natCast_nonzero [CharP K p] (hn : 0 < n) (hp : n < p) : (n:K) ≠ 0 :=
  fun he => hn.ne' (cast_inj_below (K := K) hp (by omega) (he.trans Nat.cast_zero.symm))

theorem Segment.constant [CharP K p] (h : Segment m n q 1 g) (hn : 0 < n) (hp : n < p)
    (hg : g.natDegree < q) (hs : q ≤ p) : g = 1 := by
  ext i
  by_cases hi : i = 0
  · rw [hi,h.g0,coeff_one_zero]
  rw [coeff_one,ite_eq_right hi]
  by_cases hq : i < q
  · have he := X_pow_dvd_iff.mp h.gap i hq
    rw [GD.theta,show GD.radial (1:Polynomial K) = 0 by simp [GD.radial],
      zero_mul,mul_zero,one_mul,zero_sub,coeff_neg,neg_eq_zero,coeff_natCast_mul,
      GD.radial_coeff] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (natCast_nonzero hn hp))).resolve_left (natCast_nonzero (by omega) (by omega : i < p))
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem specialize [CharZero K] [IsAlgClosed K] [IsAlgClosed E] [CharP E p]
    (φ : A →+* E) (hm : 0 < m) (hn : 0 < n)
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (hc : c ≠ 0)
    (he : GD.theta m n f g = C c*X^q) (hq : f.natDegree+g.natDegree = q)
    (hq' : 0 < q) (hp : max (m*f.natDegree) (n*g.natDegree) < p)
    (hj : GD.Jet k r s f u) (hu : u.natDegree < s) (hr : r < p) (hs : s ≤ p) :
    ∃ (a : K) (F G U : Polynomial A), a ≠ 0 ∧ F.map A.subtype = dilate a f ∧
      G.map A.subtype = dilate a g ∧ U.map A.subtype = dilate a u ∧
      (F.map φ).natDegree = f.natDegree ∧ (G.map φ).natDegree = g.natDegree ∧
      (U.map φ).natDegree < s ∧ Segment m n q (F.map φ) (G.map φ) ∧
      Segment k r s (F.map φ) (U.map φ) := by
  obtain ⟨l,hl,hl'⟩ := balance hm hn hq' hf hg hc he
  have hu0 : u.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hj.value]
  let b : Fin 4 → Polynomial K := ![f,g,l,u]
  have hb (i : Fin 4) : (b i).natDegree ≤ p := by
    have hf' := Nat.le_mul_of_pos_left f.natDegree hm
    have hg' := Nat.le_mul_of_pos_left g.natDegree hn
    fin_cases i <;> simp only [b,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk] <;> omega
  have hb0 (i : Fin 4) : (b i).coeff 0 = 1 := by
    fin_cases i
    · exact hf
    · exact hg
    · exact hl.l0
    · exact hu0
  have hb' : ∃ i, (b i).natDegree ≠ 0 := by
    by_cases hz : f.natDegree = 0
    · exact ⟨1,show g.natDegree ≠ 0 by omega⟩
    exact ⟨0,hz⟩
  obtain ⟨a,w,ha,hw,i,j,hj',hw'⟩ := integral_family A b hb hb0 hb'
  have hb₁ : Balance m n q (w 0) (w 1) (w 2) := by
    apply Balance.of_map A.subtype A.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  have h₁ : Segment m n q f g := ⟨hf,hg,by rw [he]; exact dvd_mul_left ..⟩
  have h₂ : Segment k r s f u := ⟨hf,hu0,hj.theta_eq⟩
  have h₃ := h₁.reduce φ (hw 0) (hw 1)
  have h₄ := h₂.reduce φ (hw 0) (hw 3)
  have df : ((w 0).map φ).natDegree ≤ f.natDegree := degree_reduce φ (hw 0)
  have dg : ((w 1).map φ).natDegree ≤ g.natDegree := degree_reduce φ (hw 1)
  have dl : ((w 2).map φ).natDegree ≤ l.natDegree := degree_reduce φ (hw 2)
  have du : ((w 3).map φ).natDegree < s := (degree_reduce φ (hw 3)).trans_lt hu
  suffices q ≤ ((w 0).map φ).natDegree+((w 1).map φ).natDegree from
    ⟨a,w 0,w 1,w 3,ha,hw 0,hw 1,hw 3,by omega,by omega,du,h₃,h₄⟩
  by_contra! hlt
  obtain ⟨hF,hG,hL⟩ := (hb₁.map φ).rigid (p := p) hm hq' (by omega)
    ((Nat.mul_le_mul_left n dg).trans_lt ((le_max_right ..).trans_lt hp)) h₃.gap hlt
  rw [hF] at h₄
  have hU := h₄.constant hj.den hr du hs
  have hz : (w i).map φ = 1 := by fin_cases i <;> assumption
  have hh := congrArg (fun P => coeff P j) hz
  simp [hw',coeff_one,hj'] at hh

end J2.Good
