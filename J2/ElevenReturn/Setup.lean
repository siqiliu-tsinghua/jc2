module

public import J2.TwinTwelve.Equations
public import J2.Check.FactorRow

/-! # The central coefficient and the fifth weight drop of the elevenfold orbit -/

@[expose] public section
noncomputable section
namespace J2.ElevenReturn
open Check TwinTwelve TwinTwelve.Finite

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d t u v z J L N : K}
    {p q l e i j : ℕ} {g r : K} {σ : ℕ → K}

variable [CharZero K]

/-- This is the first unforced coefficient of the error after completing
the square, before any assertion of nonvanishing. -/
def gap (P : Plane K) :=
  entry P 3 1+entry P 1 4-(entry P 1 5*entry P 0 7+entry P 0 6*entry P 1 6)/2+
    3*entry P 1 6*(entry P 0 7)^2/8

def gapFact : Fact :=
  (tag 2 3 1,8,[(label 4,8),(tag 2 1 4,-8),(tag 2 0 6*tag 2 1 6,4),
    (tag 2 1 5*tag 2 0 7,4),(tag 2 1 6*tag 2 0 7*tag 2 0 7,-3)])

def origin : Fact := (tag 2 2 5,1,[(1,-2)])

structure Ready (σ : ℕ → K) : Prop extends Exact 3 2 1 σ where
  gap_eq : eval σ (form gapFact) = 0

theorem prepare (h : Scaled 3 2 1 P Q J L N a b c) :
    Ready (assign P Q J L N a b c (gap P) 0) := by
  refine ⟨exact_of h (by decide) (by decide) _ _,?_⟩
  rw [gapFact,eval_form]
  simp (disch := decide) only [eval,value_mul,read_tag,ite_true,Int.cast_ofNat,
    Int.cast_neg,Nat.cast_ofNat,read_label (i := 4)]
  simp only [inputs,ite_true,ite_false,Nat.reduceEqDiff,gap]
  ring

theorem forced_mid (h : Exact 3 2 1 σ) : eval σ (form origin) = 0 := by
  rcases h.mid with hz|hz
  · have ha : eval σ (form (tag 2 2 5,1,[])) = 0 := by simp [eval_form,eval,hz]
    have hb := (once _ ha).simpleRow (h.rows 1 16) 1 1 16 (tag 3 2 9,1,[]) (by decide +kernel)
    have hc := ((once _ hb).cons ha).simpleRow (h.rows 5 10) 1 1 48 (tag 3 6 3,1,[])
      (by decide +kernel)
    have he : value σ (tag 3 6 3) = 0 := by simpa [eval_form,eval] using hc
    exact absurd he h.last
  simp [origin,eval_form,eval,hz,value_one]

theorem Ready.base (h : Ready σ) : eval σ (form origin) = 0 := forced_mid h.toExact

end J2.ElevenReturn
