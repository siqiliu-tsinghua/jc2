module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualTop

/-! # Quadratic residuals when both inverse multipliers are bounded by the root scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

variable {η : Point (ResidueField O)}

/-- Apply an arbitrary mask to the table when taking a leading term. -/
def crop (keep : Mon → Bool) (τ : Terms) : Terms := τ.filter fun p => keep p.1

theorem value_crop {keep : Mon → Bool}
    (hr : ∀ p ∈ τ, Red O (d*ξ.value p.1) (if keep p.1 then η.value p.1 else 0)) :
    Red O (d*Seven.coeffs ξ τ) (Seven.coeffs η (crop keep τ)) := by
  induction τ with
  | nil => simpa [crop,Seven.coeffs] using Red.zero O
  | cons a l ih =>
    obtain ⟨m,k⟩ := a
    have hx := hr (m,k) List.mem_cons_self
    have hy := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    simp only [crop,List.filter_cons,Seven.coeffs,mul_add] at *
    convert ((Red.nat O k).mul hx).add hy using 1
    · ring
    split <;> simp [Seven.coeffs]

theorem scale_value (d : K) (hs : Red O (d*ξ.s) η.s) (ht : Red O (d*ξ.t) η.t)
    (ha : Red O (d*ξ.a) η.a) (hb : Red O (d*ξ.b) η.b) (hc : Red O (d*ξ.c) η.c)
    (hi : Red O (d*ξ.j) η.j) (hj : Red O (d*ξ.k) η.k) (m : Mon) :
    Red O (d^level m*ξ.value m) (η.value m) := by
  obtain ⟨s,t,a,b,c,i,j⟩ := m
  convert ((((((hs.pow s).mul (ht.pow t)).mul (ha.pow a)).mul (hb.pow b)).mul (hc.pow c)).mul
    (hi.pow i)).mul (hj.pow j) using 1
  simp only [level,Point.value,pow_add,mul_pow]
  ring
  rfl

def quadratic (m : Mon) := decide (level m = 2)

def AtLeast (τ : Terms) (n : ℕ) := ∀ p ∈ τ, n ≤ level p.1

instance (τ : Terms) (n : ℕ) : Decidable (AtLeast τ n) := by unfold AtLeast; infer_instance

set_option maxRecDepth 12000 in
theorem starts_at_two : ∀ i : Fin 12, AtLeast (rhs (42+i)) 2 := by decide +kernel

namespace Stage
variable (st : Stage O h v z ξ δ S T A B F) (hi : Red O (δ^2*ξ.j) I)
    (hj : Red O (δ^2*ξ.k) J)
include st hi hj

theorem uniform (m : Mon) :
    Red O (δ^(2*level m)*ξ.value m) ((Seven.Point.mk S T A B 0 I J).value m) := by
  rw [pow_mul]
  exact scale_value _ st.first.s st.first.t st.first.a st.first.b st.first.c hi hj m

theorem second : Precision O h ξ (δ^4) :=
  st.scaled (by decide) fun m _ hd => Fold.lower st.nz st.small
    (st.uniform hi hj m) (by unfold useMon at hd; omega)

theorem quadratic_value (hk : k < 12) :
    Red O (δ^4*out ξ (42+k))
      (Seven.coeffs ⟨S,T,A,B,0,I,J⟩ (crop quadratic (rhs (42+k)))) := by
  apply value_crop
  intro p hp
  have hl : 2 ≤ level p.1 := starts_at_two ⟨k,hk⟩ p hp
  simp only [quadratic,decide_eq_true_eq]
  split
  next he => simpa only [he,show 2*2=4 by rfl] using st.uniform hi hj p.1
  exact Fold.lower st.nz st.small (st.uniform hi hj p.1) (by omega)

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem quadratic_zero (hk : k < 10) :
    Seven.coeffs ⟨S,T,A,B,0,I,J⟩ (crop quadratic (rhs (42+k))) = 0 :=
  (st.quadratic_value hi hj (by omega : k < 12)).unique
    (st.src.response (st.second hi hj) hk)

end Stage

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
