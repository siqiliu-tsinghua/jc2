module

public import J2.ShortNine.Shapes
public import J2.TwoTwenty.Frobenius

/-! # Integral square root and the zero resonance coordinate -/

@[expose] public section
noncomputable section
namespace J2.ShortNine
open Polynomial TwoTwenty

variable {K E : Type*} [Field K] [Field E] {A : ValuationSubring K}
    {f g k : Polynomial K} {p : Coords K} {F G U : Polynomial A} {J d : K}

/-- In the absence of the resonant column, normalization is on the
hyperplane where its coordinate vanishes. -/
def Feasible (k : Polynomial E) : Prop :=
  ∃ p : Coords E, p.active ∧ p.l = 0 ∧ System 5 20 k.coeff (fun _ => 0) p

theorem integral [CharZero K] (hp : Pure 2 5 f g J) (hk : GD.Jet 1 2 31 f k)
    (hF : F.map A.subtype = Good.dilate d f)
    (hG : G.map A.subtype = Good.dilate d g) :
    ∃ U : Polynomial A, GD.Agree 31 (U.map A.subtype) (Good.dilate d k) ∧
      GD.Agree 31 (U^2) F := by
  have hf : F.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hF,Good.coeff_dilate,hp.f0,pow_zero,mul_one,map_one]
  have he := hk.congr
  rw [pow_one] at he
  have hq : GD.Agree 31 (Good.dilate d k*(F^2).map A.subtype) (G.map A.subtype) := by
    rw [Polynomial.map_pow,hF,hG,← map_pow,← map_mul]
    apply Good.agree_stretch _ d
    refine ((GD.Agree.refl k).mul (he.symm.pow 2)).trans ?_
    rw [← pow_mul,← pow_succ']
    exact hp.root hk
  obtain ⟨U,hU⟩ := Good.integral_jet A.subtype (by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf,one_pow] : (F^2).coeff 0 = 1) hq
  refine ⟨U,hU,GD.Agree.of_map A.subtype A.subtype_injective ?_⟩
  rw [Polynomial.map_pow,hF]
  apply (hU.pow 2).trans
  rw [← map_pow]
  exact Good.agree_stretch he d

variable [IsAlgClosed K] [CharZero K] [CharP E 31]

theorem specialize (φ : A →+* E) [IsLocalHom φ]
    (hs : System (3/13) (9/2) (U.map A.subtype).coeff (fun _ => 0) p)
    (hp : p.active) (hl : p.l = 0) : Feasible (U.map φ) := by
  have hx : (31:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 31
  obtain ⟨n,hn,h₁⟩ := lift_ratio φ 3 13 5 (Good.natCast_nonzero (by decide) (by decide))
    (by push_cast; linear_combination 2*hx)
  obtain ⟨v,hv,h₂⟩ := lift_ratio φ 9 2 20 (Good.natCast_nonzero (by decide) (by decide))
    (by push_cast; linear_combination hx)
  obtain ⟨d,q,hq,hy⟩ := hp.normalize φ
  have ht : System n v U.coeff (fun _ => 0) q := by
    apply System.of_map A.subtype A.subtype_injective
    rw [hq,hn,hv]
    push_cast
    exact (hs.scale d).congr (fun i _ => coeff_map ..) (fun _ _ _ => by simp)
  have h₀ : q.l = 0 := by
    apply A.subtype_injective
    change (q.map A.subtype).l = A.subtype 0
    rw [hq]
    simp [Coords.scale,hl]
  have hr := ht.map φ
  rw [h₁,h₂] at hr
  refine ⟨_,hy,by simp [Coords.map,h₀],hr.congr (fun i _ => (coeff_map ..).symm) ?_⟩
  simp

theorem input {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 55 2 5 45 10 5 1 5 4 9)
    (φ : A →+* E) [IsLocalHom φ] [IsAlgClosed E] :
    ∃ k f : Polynomial E, Feasible k ∧ GD.Agree 31 (k^2) f ∧ Shape f := by
  obtain ⟨f,g,k,J,a,c,l,b,w,hp,hk,hs⟩ := no_resonance h
  obtain ⟨d,F,G,L,hd,hF,hG,hS⟩ := reduce hp φ
  obtain ⟨U,hU,hf⟩ := integral hp hk hF hG
  have ha : (point a c 0 b w).active := .inl one_ne_zero
  have ht : System (3/13) (9/2) k.coeff (fun _ => 0) (point a c 0 b w) :=
    hs.replace_tail (l := 0) (by simp)
  refine ⟨U.map φ,F.map φ,?_,?_,hS.shape⟩
  · apply specialize φ _ (ha.turn hd) (by simp [Coords.turn,point])
    refine (ht.turn hd).congr ?_ (by simp [weights])
    intro i hi
    rw [hU.coeff (by omega : i < 31),Good.coeff_dilate,weights]
  simpa only [Polynomial.map_pow] using hf.map φ

end J2.ShortNine
