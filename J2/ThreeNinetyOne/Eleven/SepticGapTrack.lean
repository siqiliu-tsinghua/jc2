module

public import J2.ThreeNinetyOne.Eleven.SepticTallEnd
public import J2.ThreeNinetyOne.Eleven.SepticGapProof

/-! # Six first-order parameters for the nonzero gap -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Gap

variable {x : ℕ → ResidueField O}

def offset (h : K[X]) := h.coeff 14-1

def errors (h : K[X]) (b : K) (i : ℕ) :=
  if i = 0 then 7
  else if i = 1 then offset h^2
  else if i < 4 then 0
  else if i < 52 then h.coeff (i-3)-(seed (i-3)).ref (offset h) 0
  else if i = 52 then high2 h.coeff 0 else b

theorem frame (hh : Match (Red O) 49 h.coeff (model (ResidueField O) true))
    (hr : ∀ i < 54, Red O (d*errors h b i) (x i)) :
    Frame O (offset h) 0 d 54 x := by
  have hc : Red O (h.coeff 14) 1 := by
    simpa [model,show sample true 14 = 1 from rfl] using hh 14 (by decide)
  refine ⟨by decide,by simpa [offset] using hc.sub (Red.one O),Red.zero O,
    hr 0 (by decide),hr 1 (by decide),?_,?_⟩
  · rw [mul_zero]
    exact hr 2 (by decide)
  rw [zero_pow (by decide : 3 ≠ 0)]
  exact hr 3 (by decide)

theorem fixes (h₇ : h.coeff 7 = (lead true:K)) (b : K) (hi : 57 ≤ i) (hi' : i < 61) :
    fixed i < 54 ∧ errors h b (fixed i) = 0 := by
  interval_cases i <;>
    norm_num [fixed,errors,offset,seed,Tangent.Layer.ref,shift,show sample true 7 = 6 by rfl,
      show sample true 14 = 1 by rfl,h₇,lead]

variable {fr : Frame O (offset h) 0 d 54 x}

theorem inputs (fr : Frame O (offset h) 0 d 54 x)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) true))
    (h₀ : h.coeff 0 = 1) (hr : ∀ i < 54, Red O (d*errors h b i) (x i)) :
    Match (Tangent.Tracks fr) 49 seed h.coeff := by
  intro i hi
  by_cases hn : i = 0
  · subst i
    rw [h₀,show seed 0 = ((1:ℕ):Tangent.Layer) by rfl]
    simpa using fr.num 1
  have hl : 3+i < 54 := by omega
  refine ⟨hh i hi,x (3+i),?_,?_⟩
  · rw [seed,ite_eq_right hn]
    exact Packs.axis x hl
  simpa only [errors,show 3+i ≠ 0 by omega,show 3+i ≠ 1 by omega,
      show ¬ 3+i < 4 by omega,show 3+i < 52 by omega,↓reduceIte,Nat.add_sub_cancel_left]
    using hr (3+i) hl

variable [CharP (ResidueField O) 7]

theorem track (y : Lifted O f g h u v z F G H U V Z)
    (h₇ : h.coeff 7 = (lead true:K))
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) true))
    (h₂ : Pattern O true 10 (high2 h.coeff))
    (fr : Frame O (offset h) 0 d 54 x)
    (hr : ∀ i < 54, Red O (d*errors h b i) (x i)) :
    ∀ i < 61, Tangent.Tracks fr (table i) 0 := by
  intro i hi
  have hh' := inputs fr hh y.unit hr
  have T := fr.rules
  unfold table
  split
  · have he := T.fourth hh' (23+i) (by omega)
    rw [pow4_eq,y.fourth.coeff (by omega),coeff_eq_zero_of_natDegree_lt (by
      have := y.df
      omega)] at he
    exact he
  split
  · have he := T.times (T.fourth hh') hh' (28+(i-26)) (by omega)
    rw [pow4_eq,conv_eq,← pow_succ,y.fifth.coeff (by omega),
      coeff_eq_zero_of_natDegree_lt (by have := y.dg; omega)] at he
    exact he
  split
  · obtain ⟨a,ha,he⟩ := h₂ (i-47) (by omega)
    have hz := (residue_rules O).far2 hh 0 (by decide)
    rw [(Tall.zeros _ true).1] at hz
    have hd : Red O (d*high2 h.coeff 0) (x 52) := hr 52 (by decide)
    have hf : Tangent.Tracks fr (factor (i-47)) (high2 h.coeff 0*a) := by
      refine ⟨by simpa [factor] using hz.mul ha,_,
        (Packs.axis x (by decide : 52 < 54)).scale _,?_⟩
      simpa [factor,Tangent.Layer.ref,mul_assoc,mul_comm (x 52)] using hd.mul ha
    have ht := T.sub (T.far2 hh' (i-47) (by omega)) hf
    rw [he,sub_self] at ht
    exact ht
  obtain ⟨hl,he⟩ := fixes h₇ b (by omega : 57 ≤ i) hi
  exact fr.axis hl ((hr _ hl).of_eq_zero (by rw [he,mul_zero]))

theorem observe [CharZero K] [IsAlgClosed K] (y : Lifted O f g h u v z F G H U V Z)
    (h₇ : h.coeff 7 = (lead true:K))
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) true))
    (h₂ : Pattern O true 10 (high2 h.coeff)) (hb : Red O b 0) :
    ∃ d, ∃ a : ℕ → ResidueField O, (∃ i < 6, a i ≠ 0) ∧
      ∀ i < 30, Red O (d*Moment.observe h.coeff b i)
        (Check.LinearMod.action 6 (Check.LinearMod.packed values) a i) := by
  obtain ⟨d,x,hr,hn⟩ := Single.nontrivial (errors h b) (by decide : 0 < 54) rfl O
  have fr := frame hh hr
  have ht := track y h₇ hh h₂ fr hr
  have hw : Tangent.Tracks fr (unitRow 53) b := by
    refine ⟨by simpa [unitRow] using hb,_,Packs.axis x (by decide : 53 < 54),?_⟩
    simpa [unitRow,Tangent.Layer.ref,errors] using hr 53 (by decide)
  refine ⟨d,Image.project (fr:=fr) certificate (fun i hi => ht _ (indices ⟨i,hi⟩)) ?_ hn⟩
  exact Moment.preserve fr.rules (inputs fr hh y.unit hr) hw

end Gap

end Septic

end J2.ThreeNinetyOne.Eleven
