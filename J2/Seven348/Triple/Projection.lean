module

public import J2.Seven348.Triple.Leading
public import J2.Seven348.Triple.Jet

/-! # Reduction of the two cubic factors and the simple sites -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
    {f T M G : K[X]} {r c : K} {s : Finset K}
    {S N : Polynomial (ResidueField A)}

theorem project [CharZero K] [IsAlgClosed K] (A : ValuationSubring K)
    [CharP (ResidueField A) 17] (d : ClockData T M G c) (hn : c ≠ 0)
    (hf : f = T^7*M) (h₀ : f.rootMultiplicity 0 = 7) (h₁ : f.rootMultiplicity 1 = 7) :
    ∃ S N, Projection A T M S N := by
  obtain ⟨U,V,W,a,ha,hu,hv,hw,he,hi,δ⟩ := clock_integral A d hn hf h₀ h₁
  obtain ⟨hG,hr⟩ := δ.cartier (residue A)
  have hz := (ha.map (residue A)).ne_zero
  rw [hr] at hz
  let S := U.map (residue A)
  let N := V.map (residue A)
  have hT : RedPoly A T S := ⟨U,hu,rfl⟩
  have hM : RedPoly A M N := ⟨V,hv,rfl⟩
  have hH : RedPoly A G (N^4) := ⟨W,hw,hG⟩
  refine ⟨S,N,hT,hM,δ.monic.map _,δ.mother.map _,(δ.monic.natDegree_map _).trans δ.degree,
    (δ.mother.natDegree_map _).trans δ.size,fun hz' => hz (by rw [hz',zero_pow (by decide)]),?_⟩
  intro z hZ
  obtain ⟨y,hy⟩ := Red.exists_of_mem (hi z hZ)
  have hd : (derivative T).eval z*M.eval z*G.eval z = A.subtype a := by
    apply mul_left_cancel₀ (by norm_num : (17:K) ≠ 0)
    have hx := congrArg (Polynomial.eval z) d.eqn
    rw [← he] at hx
    simp only [eval_mul,eval_sub,eval_ofNat,hZ,eval_C] at hx
    linear_combination hx
  have hx := (((hT.deriv.eval hy).mul (hM.eval hy)).mul (hH.eval hy)).eq
    (show Red A (A.subtype a) (residue A a) from ⟨a,rfl,rfl⟩) hd
  rw [eval_pow,hr] at hx
  refine ⟨y,hy,?_⟩
  linear_combination hx

theorem Projection.root (p : Projection A T M S N) {z : K} (hz : T.eval z = 0)
    {y : ResidueField A} (hy : Red A z y) :
    S.eval y = 0 ∧ (derivative S).eval y ≠ 0 ∧ N.eval y ≠ 0 ∧
    (derivative S).eval y*(N.eval y)^5 = (N.coeff 2-S.coeff 2)^17 := by
  obtain ⟨w,hw,he⟩ := p.sites _ hz
  rw [hw.unique hy] at he
  have hn := pow_ne_zero 17 p.distinct
  rw [← he] at hn
  exact ⟨(p.first.eval hy).of_eq_zero hz,left_ne_zero_of_mul hn,
    fun h => (right_ne_zero_of_mul hn) (by rw [h,zero_pow (by decide)]),he⟩

theorem taylor_red {z : K} {y : ResidueField A} (p : RedPoly A T S) (q : Red A z y) :
    RedPoly A (taylor z T) (taylor y S) := by
  obtain ⟨U,rfl,rfl⟩ := p
  obtain ⟨a,rfl,rfl⟩ := q
  exact ⟨taylor a U,map_taylor ..,map_taylor ..⟩

theorem Projection.chart (p : Projection A T M S N) {z g h ε : K} {y : ResidueField A}
    (w : Window z T ε g h) (hy : Red A z y) :
    ∃ e i j, Window y S e i j ∧ Red A ε e ∧ Red A g i ∧ Red A h j := by
  obtain ⟨hz,he,_,_⟩ := p.root w.root hy
  have hd := p.first.deriv.eval hy
  rw [w.simple] at hd
  exact ⟨_,_,_,⟨hz,rfl,he,(div_mul_cancel₀ _ he).symm,inv_mul_cancel₀ he,p.monic,p.degree⟩,
    hd,((taylor_red p.first hy).coeff 2).divide hd he g (by rw [w.slope,mul_comm]),
    (Red.one A).solve hd he (by rw [mul_comm,w.last]) (mul_inv_cancel₀ he)⟩

end J2.Seven348.Triple
