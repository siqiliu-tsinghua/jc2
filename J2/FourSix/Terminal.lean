module

public import J2.FourSix.Fork
public import J2.OneFifty.Terminal

/-! # The first nonpolynomial coefficient of a triple angle stops the square at order 34 -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H S : Plane K} {z w v : K} {f : K[X]} {q : ℕ}

omit [IsAlgClosed K] in
theorem gap {A B Z : K[X]} (h : OneFifty.Shape (GD.unitLeading A) (GD.unitLeading B))
    (hz : Z.natDegree = 3) (h₀ : Z.coeff 0 = 0) (h₂ : Z.coeff 2 = 0)
    (he : ∀ i, 2 ≤ i → A.coeff i = (Z^2).coeff i) : False := by
  have h₄ : A.coeff 4 = 2*Z.coeff 1*Z.coeff 3 := by
    rw [he _ (by decide),sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => Z.coeff j*Z.coeff k)]
    norm_num [Finset.sum_range_succ,h₀,h₂]
    ring
  have ht : A.coeff 2 = Z.coeff 1^2 := by
    rw [he _ (by decide),sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => Z.coeff j*Z.coeff k)]
    norm_num [Finset.sum_range_succ,h₀,sq]
  have h₆ : A.coeff 6 = Z.coeff 3^2 := by
    rw [he _ (by decide),← hz,show 6 = 2*Z.natDegree by omega,← natDegree_pow,
      coeff_natDegree,leadingCoeff_pow,coeff_natDegree]
  obtain ⟨a,hn,ha,hb,_⟩ := h.coefficients
  have hc : (GD.unitLeading A).coeff 6 = 1 := h.da ▸ h.ma.coeff_natDegree
  rw [GD.unitLeading,coeff_mul_C,h₄] at ha
  rw [GD.unitLeading,coeff_mul_C,ht] at hb
  rw [GD.unitLeading,coeff_mul_C,h₆] at hc
  apply pow_ne_zero 2 hn
  linear_combination (1/6)*(2*Z.coeff 1*Z.coeff 3*A.leadingCoeff⁻¹+2*a)*ha -
    (1/3)*hb - (2/3)*Z.coeff 1^2*A.leadingCoeff⁻¹*hc

theorem terminal (h : Chart P Q 2 3 14 7 3) (t : Tie P Q 2 3 3 9 2)
    (hd : x K^19 ∣ P-S^2) : False := by
  have ha := h.first.column_degree t.ap t.bp t.first
  have hb := h.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hn,hj⟩ := h.equation
  have hh : OneFifty.Shape (GD.unitLeading (initialCol P 9 2 6))
      (GD.unitLeading (initialCol Q 9 2 9)) := by
    refine OneFifty.shape_of_pair ha hb ?_ ?_ (J := (2:K)*J) ?_ (mul_ne_zero (by norm_num) hn)
    · intro i h₀ h₂ h₄ h₆
      by_cases hi : 6 < i
      · exact coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi)
      exact t.first.initial_gap t.coprime (by omega) (by omega)
    · intro i h₁ h₃ h₅ h₇ h₉
      by_cases hi : 9 < i
      · exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
      exact t.second.initial_gap t.coprime (by omega) (by omega)
    · simpa using t.end_eqn hj (d := 1) (by decide) (by decide) (by decide)
  have hs := starts_pow h.first hd.choose_spec (by decide) (by decide)
  have hS := hs.square_bound h.first (by decide) t.first hd (by decide) (by decide)
  refine gap hh (hs.column_degree t.ap t.bp hS) (hS.initial_gap t.coprime (by decide) (by decide))
    (hS.initial_gap t.coprime (by decide) (by decide)) ?_
  intro i hi
  have he : (↑(2:ℕ):ℤ)*-((↑(9:ℕ):ℤ)*↑(3:ℕ)) = -((↑(9:ℕ):ℤ)*↑(2*3:ℕ)) := by decide
  have h₂ := hS.pow 2
  rw [he] at h₂
  have hi := t.first.initial_equal h₂ hd (i := i) (by omega)
  rw [initialCol,initialCol,← he,hS.reindex_pow,map_pow] at hi
  exact hi

theorem short (h : Chart (center z P) (center z Q) 2 3 26 9 6) :
    ¬ x K^35 ∣ P-S^2 := by
  intro hd
  obtain ⟨U,V,H,w,v,path,s⟩ := fork h
  obtain ⟨T,hT⟩ := path.power hd
  obtain ⟨W,hW⟩ := s.lift hT
  obtain ⟨A,B,ps,g,t⟩ := OneFifty.terminal_chart (s.child s.left)
  obtain ⟨R,hR⟩ := ps.power hW
  exact terminal g t hR

end J2.FourSix
