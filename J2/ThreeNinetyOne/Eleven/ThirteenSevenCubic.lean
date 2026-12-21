module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenRows

/-! # Recovering the low part from its six cubic evaluations -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Seven

/-- Twice the cubic interpolant at the given velocities. -/
def mix (u v z : K) (r : ℕ → K) :=
  (2*u^3-3*u^2*v+u*v^2-2*u*z)*r 0+(2*v^3+4*u^2*v-6*u*v^2-2*v*z)*r 1+
  (4*u^2*v-2*u*v^2)*r 2+(u*v^2-u^2*v)*r 3+2*u*z*r 4+2*v*z*r 5

def response (P : K → K → K → K) (i : ℕ) :=
  P (node i).1 (node i).2.1 (node i).2.2

def Cubic (P : K → K → K → K) : Prop :=
  ∃ a b c d e f : K, ∀ u v z, P u v z =
    a*u^3+b*u^2*v+c*u*v^2+d*v^3+e*u*z+f*v*z

namespace Cubic
variable {P Q : K → K → K → K}

theorem interpolate (hp : Cubic P) (u v z : K) :
    2*P u v z = mix u v z (response P) := by
  obtain ⟨a,b,c,d,e,f,he⟩ := hp
  simp [mix,response,node,he]
  ring

theorem zero : Cubic (fun _ _ _ => (0:K)) :=
  ⟨0,0,0,0,0,0,fun _ _ _ => by ring⟩

theorem linear (hp : Cubic P) (hq : Cubic Q) (x y : K) :
    Cubic (fun u v z => x*P u v z+y*Q u v z) := by
  obtain ⟨a,b,c,d,e,f,he⟩ := hp
  obtain ⟨i,j,k,l,m,n,hj⟩ := hq
  refine ⟨x*a+y*i,x*b+y*j,x*c+y*k,x*d+y*l,x*e+y*m,x*f+y*n,?_⟩
  intro u v z
  simp only [he,hj]
  ring

theorem quadratic (r : ℕ → K) (i : ℕ) :
    ∃ a b c, ∀ u v, move 0 u v (move 1 u v r) i = a*u^2+b*u*v+c*v^2 := by
  let f (u v : K) := move 0 u v (move 1 u v r) i
  refine ⟨f 1 0,f 1 1-f 1 0-f 0 1,f 0 1,?_⟩
  intro u v
  simp only [f,move,back]
  split_ifs <;> ring

theorem forced (r : ℕ → K) (i : ℕ) : Cubic (fun u v z => force3 r u v z i) := by
  obtain ⟨a,b,c,hs⟩ := quadratic r i
  have ht : ∃ d e f, ∀ u v, back 1 (move 0 u v (move 1 u v r)) i = d*u^2+e*u*v+f*v^2 := by
    by_cases hi : 1 ≤ i
    · simpa only [back,ite_eq_left hi] using quadratic r (i-1)
    exact ⟨0,0,0,fun u v => by simp [back,hi]⟩
  obtain ⟨d,e,f,ht⟩ := ht
  let x : K := ((8*i+5*0:ℕ):K)-48-5
  let y : K := ((8*i+4*0:ℕ):K)-56-4
  refine ⟨6*x*a,6*(x*b+y*d),6*(x*c+y*e),6*y*f,-6*12*back 2 r i,
    -6*24*((i:K)-8)*back 3 r i,?_⟩
  intro u v z
  dsimp only [force3]
  rw [move,hs,ht]
  simp only [x,y,Nat.cast_ofNat]
  ring

theorem strip {r : ℕ → K} {p : K → K → K → ℕ → K}
    (hp : ∀ i, Cubic (fun u v z => p u v z i)) (k i : ℕ) :
    Cubic (fun u v z => peel r 6 31 k (p u v z) i) := by
  let a : K := ((31+k:ℕ):K)
  let b : K := (a-((6*(i-k):ℕ):K))*back k r i
  have he := (hp i).linear (hp k) a (-b)
  convert he using 1
  funext u v z
  unfold peel a b
  ring

theorem low (r : ℕ → K) (i : ℕ) :
    Cubic (fun u v z => low3 r u v z i) := by
  apply strip (p:=fun u v z => peel r 6 31 1 (peel r 6 31 0 (force3 r u v z)))
  intro j
  apply strip (p:=fun u v z => peel r 6 31 0 (force3 r u v z))
  intro k
  exact strip (p:=force3 r) (forced r) _ _

theorem measured (h : K[X]) (l : Form) : Cubic (l.botValue h) := by
  change Cubic (fun u v z => expression (point h) (sample K h.coeff u v z) l.plan)
  induction l.plan with
  | nil => exact zero
  | cons m pl ih =>
    obtain ⟨i,t⟩ := m
    have he : Cubic (fun u v z => sample K h.coeff u v z i) := by
      simp only [sample]
      by_cases hi : i < 9
      · simp only [ite_eq_left hi]
        exact low _ _
      simp only [ite_eq_right hi,Nat.cast_zero]
      exact zero (K:=K)
    simpa only [expression,one_mul] using he.linear ih (coeffs (point h) t) 1

end Cubic
end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
