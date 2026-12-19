module

public import J2.ThreeEightyFour.TwelveSigned

/-! # Affine charts for the three simple and three triple sites -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial

variable {K : Type*} [Field K] {A L M B R T : K[X]} {a b c d u v w x y z : K}

def cubic (a b d : K) := X^3+C a*X^2+C b*X+C d

theorem cubic_of_monic (hm : A.Monic) (hd : A.natDegree = 3) :
    ∃ a b d : K, A = cubic a b d := by
  have ht : A.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  refine ⟨A.coeff 2,A.coeff 1,A.coeff 0,?_⟩
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow,hd]
  simp [cubic,Finset.sum_range_succ,ht]
  ring

def turn (A : K[X]) (x y : K) (n : ℕ) := C (y^n)⁻¹*A.comp (C x+C y*X)

theorem turn_monic {n : ℕ} (hm : A.Monic) (hd : A.natDegree = n) (x : K) (hy : y ≠ 0) :
    (turn A x y n).Monic ∧ (turn A x y n).natDegree = n := by
  have ht : (C x+C y*X).natDegree = 1 := by
    rw [add_comm,natDegree_add_C,natDegree_C_mul hy,natDegree_X]
  have hl : (C x+C y*X).leadingCoeff = y := by
    rw [leadingCoeff,ht]
    simp
  rw [turn,Monic,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by omega),
    hl,hd,hm.leadingCoeff,one_mul,inv_mul_cancel₀ (pow_ne_zero _ hy),
    natDegree_C_mul (inv_ne_zero (pow_ne_zero _ hy)),natDegree_comp,hd,ht,mul_one]
  exact ⟨rfl,rfl⟩

structure System31 (A L : K[X]) : Prop where
  origin : ∃ M c, Cubics A L M c
  relation : ∃ B R v, Relations A L B R v

theorem System31.turn (h : System31 A L) (x : K) (hy : y ≠ 0) :
    System31 (Twelve.turn A x y 3) (Twelve.turn L x y 3) := by
  obtain ⟨M,c,g⟩ := h.origin
  obtain ⟨B,R,v,r⟩ := h.relation
  have ht : (C x+C y*X).natDegree = 1 := by
    rw [add_comm,natDegree_add_C,natDegree_C_mul hy,natDegree_X]
  have hd : derivative (C x+C y*X) = C y := by simp [derivative_mul]
  obtain ⟨ma,da⟩ := turn_monic g.am g.da x hy
  obtain ⟨ml,dl⟩ := turn_monic g.lm g.dl x hy
  obtain ⟨mm,dm⟩ := turn_monic g.mm g.dm x hy
  refine ⟨⟨_,(y^3)⁻¹^2*(y^12)⁻¹*y*c,ma,ml,mm,da,dl,dm,?_,?_⟩,
    ⟨_,_,_,r.change (y^3)⁻¹ ht hd⟩⟩
  · have hc := g.cn
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hy)))
      (inv_ne_zero (pow_ne_zero _ hy))) hy) hc
  · have he := congrArg (fun p => comp p (C x+C y*X)) g.eqn
    simp only [balance,add_comp,sub_comp,mul_comp,ofNat_comp,C_comp] at he
    simp only [balance,Twelve.turn,derivative_C_mul,derivative_comp,hd,map_mul,map_pow]
    linear_combination C (y^3)⁻¹^2*C (y^12)⁻¹*C y*he

theorem System31.chart (h : System31 A L) (x : K) (hy : y ≠ 0)
    (he : Twelve.turn L x y 3 - Twelve.turn A x y 3 = C u*X^2+C v*X+C w) :
    ∃ a b d : K, System31 (cubic a b d) (cubic (a+u) (b+v) (d+w)) := by
  have g := h.turn x hy
  obtain ⟨M,c,r⟩ := g.origin
  obtain ⟨a,b,d,ha⟩ := cubic_of_monic r.am r.da
  have hl : Twelve.turn L x y 3 = cubic (a+u) (b+v) (d+w) := by
    rw [sub_eq_iff_eq_add.mp he,ha]
    simp only [cubic,map_add]
    ring
  rw [ha,hl] at g
  exact ⟨a,b,d,g⟩

theorem System31.trichotomy [CharP K 31] (h : System31 A L) :
    ∃ a b d v : K, System31 (cubic a b d) (cubic a b (d+v)) ∨
      System31 (cubic a b d) (cubic a (b+v) d) ∨
      System31 (cubic a b d) (cubic (a+1) b (d+v)) := by
  obtain ⟨M,c,g⟩ := h.origin
  obtain ⟨a,b,d,ha⟩ := cubic_of_monic g.am g.da
  obtain ⟨r,s,t,hl⟩ := cubic_of_monic g.lm g.dl
  let u := r-a
  let v := s-b
  let w := t-d
  have hf : L-A = C u*X^2+C v*X+C w := by
    rw [hl,ha]
    simp only [cubic,u,v,w,map_sub]
    ring
  have he (x y : K) :
      Twelve.turn L x y 3 - Twelve.turn A x y 3 =
      C (y^3)⁻¹*(C u*(C x+C y*X)^2+C v*(C x+C y*X)+C w) := by
    rw [Twelve.turn,Twelve.turn,← mul_sub,← sub_comp,hf]
    simp [add_comp,mul_comp,pow_comp]
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · have hs : L = cubic a b (d+w) := by
        rw [sub_eq_iff_eq_add.mp hf,ha,hu,hv]
        simp [cubic]
        ring
      exact ⟨a,b,d,w,.inl (ha ▸ hs ▸ h)⟩
    let x := -w/v
    have hz : C v*C x+C w = 0 := by
      rw [← map_mul,← map_add,show v*x+w = 0 by unfold x; field_simp; ring,map_zero]
    obtain ⟨a',b',d',q⟩ := h.chart (u := 0) (v := v) (w := 0) x one_ne_zero (by
      rw [he,hu]
      simp
      linear_combination hz)
    simp only [add_zero] at q
    exact ⟨a',b',d',v,.inr (.inl q)⟩
  have h₂ : (2:K) ≠ 0 := by
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K 31 2).mp (by decide))
  let x := -v/(2*u)
  let δ := (u^3)⁻¹*(u*x^2+v*x+w)
  have hz : 2*C u*C x+C v = 0 := by
    have hc : 2*u*x+v = 0 := by unfold x; field_simp; ring
    simpa [map_ofNat] using congrArg (C (R := K)) hc
  have hm : C (u^3)⁻¹*C u^3 = 1 := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hu),map_one]
  obtain ⟨a',b',d',q⟩ := h.chart (u := 1) (v := 0) (w := δ) x hu (by
    rw [he]
    simp only [δ,map_add,map_mul,map_pow,map_one,map_zero]
    linear_combination X^2*hm+C (u^3)⁻¹*C u*X*hz)
  rw [add_zero] at q
  exact ⟨a',b',d',δ,.inr (.inr q)⟩

end J2.ThreeEightyFour.Twelve
