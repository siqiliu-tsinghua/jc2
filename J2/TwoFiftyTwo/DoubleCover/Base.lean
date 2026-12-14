module

public import J2.TwoFiftyTwo.DoubleCover.Top

/-! # Reduction of the leading parameters to two rational cases and one sextic -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Check

variable {K : Type*} [Field K] {σ : ℕ → K} {l b j : K}

def sextic (l : K) :=
  27-216*l+774*l^2-1588*l^3+1953*l^4-1350*l^5+405*l^6

def linearCoeff (l : K) :=
  -2169+15270*l-45553*l^2+74772*l^3-66960*l^4+25920*l^5

def sourceCoeff (l : K) :=
  -7182+46752*l-135038*l^2+215748*l^3-189000*l^4+71280*l^5

def oddBase : Book :=
  [(0,1,[(1,27),(L,-216),(L^2,774),(L^3,-1588),(L^4,1953),(L^5,-1350),(L^6,405)]),
   (A,1,[(1,1)]),(U,1,[(1,1)]),(V,1,[]),
   (B,405,[(1,-2169),(L,15270),(L^2,-45553),(L^3,74772),(L^4,-66960),(L^5,25920)]),
   (jacobian,405,[(1,-7182),(L,46752),(L^2,-135038),(L^3,215748),(L^4,-189000),(L^5,71280)])]

def positiveBase : Book :=
  [(0,1,[]),(A,1,[]),(B,1,[(1,1)]),(U,1,[(1,1)]),(L,1,[]),(V,1,[]),
    (jacobian,1,[(1,12)])]

def negativeBase : Book :=
  [(0,1,[]),(A,1,[]),(B,1,[(1,1)]),(U,1,[]),(L,1,[(1,1)]),(V,1,[]),
    (jacobian,1,[(1,-12)])]

variable [CharZero K]

theorem eliminate (hm : modulus b = 0) (he : (l-1)^2+b*(4*l-3) = 0)
    (hj : j = 6*b*(4*b-1)*(2*l-1)) :
    sextic l = 0 ∧ linearCoeff l = 405*b ∧ sourceCoeff l = 405*j := by
  have hn : 4*l-3 ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at he
    have hl : l = 1 := by simpa [sub_eq_zero] using he
    rw [hl] at hz
    norm_num at hz
  have hs : sextic l = 0 := by
    unfold sextic
    unfold modulus at hm
    linear_combination (4*l-3)^3*hm +
      (63*(4*l-3)^2-270*(4*l-3)*(b*(4*l-3)-(l-1)^2)+
        405*((b*(4*l-3))^2-b*(4*l-3)*(l-1)^2+(l-1)^4))*he
  refine ⟨hs,?_,?_⟩
  · apply mul_left_cancel₀ hn
    unfold sextic at hs
    unfold linearCoeff
    linear_combination 256*hs-405*he
  · apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    unfold sextic at hs
    unfold sourceCoeff
    linear_combination (2816*l-2304)*hs - 405*(4*l-3)^2*hj -
      405*6*(2*l-1)*(4*(b*(4*l-3)-(l-1)^2)-(4*l-3))*he

theorem Data.odd (h : Data σ) (ha : value σ A = 1) : Holds σ oddBase := by
  obtain ⟨hm,hj,he⟩ := h.other ha
  have hu : value σ U = 1 := h.low.resolve_right fun hz =>
    h.jn (by rw [hj,hz.1];ring)
  rw [hu] at hj he
  simp only [mul_one,one_pow] at hj he
  obtain ⟨hs,hb,hJ⟩ := eliminate hm he hj
  unfold sextic at hs
  unfold linearCoeff at hb
  unfold sourceCoeff at hJ
  intro f hf
  simp only [oddBase,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [eval_form,eval,value_pow,value_one,h.vanish,ha,hu,show value σ 0 = 0 by simp [value]]
  · linear_combination hs
  · linear_combination hb
  · linear_combination hJ

theorem Data.cases (h : Data σ) :
    Holds σ oddBase ∨ Holds σ positiveBase ∨ Holds σ negativeBase := by
  rcases h.high with ha|⟨ha,hb⟩
  · exact .inl (h.odd ha)
  right
  obtain ⟨hp,hj⟩ := h.even ha hb
  rcases h.low with hu|⟨hu,hl⟩
  · have hl : value σ L = 0 := by simpa [hu] using hp
    left
    intro f hf
    simp only [positiveBase,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [eval_form,eval,value_one,ha,hb,h.vanish,hj,hu,hl,show value σ 0 = 0 by simp [value]]
  · have hl' : value σ L = 1 := hl.resolve_right fun hz => h.jn (by rw [hj,hu,hz];ring)
    right
    intro f hf
    simp only [negativeBase,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [eval_form,eval,value_one,ha,hb,h.vanish,hj,hu,hl',show value σ 0 = 0 by simp [value]]

end J2.TwoFiftyTwo.DoubleCover
