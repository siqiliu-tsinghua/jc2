module

public import J2.TwentyFour396.Modular
public import J2.Good.Specialize
import J2.GD.Jet.Truncate
import J2.Good.Closed
import J2.SevenTen.Dilation

/-! # Specialization at the chosen place over 43, including the infinite chart -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}

def Limit (Y : K[X]) : Prop := ∃ (x : Fin 6 → K) (z u : K),
  x ≠ 0 ∧ (u = 1 ∨ (u = 0 ∧ z = 1)) ∧ Live (units43 K) Y.coeff z u x

structure Plate (F G Y : K[X]) : Prop where
  df : F.natDegree = 7
  dg : G.natDegree = 9
  base : Segment 4 3 16 F G
  root : Segment 1 3 6 F Y

private theorem line_scale (O : ValuationSubring K) (v : K) :
    ∃ u : K, ∃ z' u' : ResidueField O, Red O (v*u) z' ∧ Red O u u' ∧
      (u' = 1 ∨ (u' = 0 ∧ z' = 1)) := by
  by_cases h : v ∈ O
  · exact ⟨1,residue O ⟨v,h⟩,1,⟨⟨v,h⟩,(mul_one _).symm,rfl⟩,Red.one O,Or.inl rfl⟩
  · have hv : v ≠ 0 := by rintro rfl; exact h O.zero_mem
    exact ⟨v⁻¹,1,0,by rw [mul_inv_cancel₀ hv]; exact Red.one O, Red.reciprocal h,
      Or.inr ⟨rfl,rfl⟩⟩

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 43]
    {s : Units3 K} {a c h d l v α b k : K} {Y : K[X]} {Y' : (ResidueField O)[X]}

theorem Conditions.specialize (e : Conditions s Y.coeff a c h d l v)
    (r : Reduced O s) (h₀ : Y.coeff 0 = 1)
    (hy : ∀ i, i < 6 → Red O (Y.coeff i*α^i) (Y'.coeff i)) : Limit Y' := by
  obtain ⟨u,z',u',hz,hu,he⟩ := line_scale O (α*v)
  let w := coords α u a c h d l
  obtain ⟨μ,_,hm,j,hj⟩ := weighted O w (fun _ => 1) (fun _ => Nat.one_pos) ⟨5,one_ne_zero⟩
  simp only [pow_one] at hm hj
  let t : Fin 6 → O := fun i => ⟨w i*μ,hm i⟩
  refine ⟨fun i => residue O (t i),z',u',?_,he,
    (e.scale h₀ α u μ).reduce r hy hz hu (fun i => ⟨t i,rfl,rfl⟩)⟩
  intro hx
  have hh : residue O (t j) = 0 := congrFun hx j
  rw [show t j = 1 from Subtype.ext hj,map_one] at hh
  exact one_ne_zero hh

variable {f g : K[X]}

theorem Corner.specialize (e : Corner f g k) (O : ValuationSubring K)
    [CharP (ResidueField O) 43] (j : GD.Jet 1 3 6 f Y) :
    ∃ α : K, ∃ F G U : (ResidueField O)[X], Plate F G U ∧
      Red O (f.coeff 1*α) (F.coeff 1) ∧
      (∀ i, i < 6 → Red O (Y.coeff i*α^i) (U.coeff i)) := by
  let := Good.closed_residue O
  obtain ⟨T,hT,dT⟩ := GD.jet_truncate 1 (by decide : 0 < 3) (by decide : 0 < 6) j.base
  obtain ⟨α,F,G,U,_,hF,_,hU,dF,dG,_,h₁,h₂⟩ :=
    Good.specialize (p:=43) (residue O) (by decide) (by decide) e.f0 e.g0
      (neg_ne_zero.mpr e.nz) e.base (by rw [e.df,e.dg]) (by decide)
      (by rw [e.df,e.dg]; decide) hT dT (by decide) (by decide)
  have rf : RedPoly O (dilate α f) (F.map (residue O)) := ⟨F,hF,rfl⟩
  have ru : RedPoly O (dilate α T) (U.map (residue O)) := ⟨U,hU,rfl⟩
  refine ⟨α,_,_,_,⟨dF.trans e.df,dG.trans e.dg,h₁,h₂⟩,?_,?_⟩
  · simpa only [coeff_dilate,pow_one] using rf.coeff 1
  · intro i hi
    have he := X_pow_dvd_iff.mp ((hT.compare j.value).mp j) i hi
    rw [coeff_sub,sub_eq_zero] at he
    rw [he,← coeff_dilate]
    exact ru.coeff i

variable {p q r : ℕ → K[X]}

theorem Layers.specialize (t : Layers p q b h k) (u : Cubic p r)
    (e : Boundary r b h d l v) (hb : Red O b 14)
    (nonzero : ∀ F G Y : (ResidueField O)[X], Plate F G Y → F.coeff 1 ≠ 0) :
    ∃ F G Y : (ResidueField O)[X], Plate F G Y ∧ F.coeff 1 = 1 ∧ Limit Y := by
  obtain ⟨s,rfl,hs⟩ := Units3.exists_normal b
  obtain ⟨a,c,ha⟩ := t.response hs
  obtain ⟨α,F,G,U,H,hF,hU⟩ := t.corner.specialize O (u.jet t.corner.f0)
  have hn := nonzero F G U H
  have hi := inv_ne_zero hn
  refine ⟨dilate (F.coeff 1)⁻¹ F,dilate (F.coeff 1)⁻¹ G,dilate (F.coeff 1)⁻¹ U,
    ⟨(SevenTen.Formal.dilate_exact hi _).trans H.df,(SevenTen.Formal.dilate_exact hi _).trans H.dg,
      SevenTen.Formal.dilate_segment H.base _,SevenTen.Formal.dilate_segment H.root _⟩,
    by rw [coeff_dilate,pow_one,mul_inv_cancel₀ hn],?_⟩
  apply ((u.lift ha).conditions e).specialize (hs.reduce hb) u.unit
    (α := α*((p 0).coeff 1*α)⁻¹)
  intro i hi'
  rw [coeff_dilate,mul_pow,← mul_assoc]
  exact (hU i hi').mul ((hF.inv hn).pow i)

end J2.TwentyFour396
