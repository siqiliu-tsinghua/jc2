module

public import J2.Good.Multiple
public import J2.Good.OrderPower

/-! # The full contracted equation for the half-step with gap 57 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

scoped instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

abbrev twist (f : K[X]) := f.map (frobenius K 19)

def slope (f : K[X]) := 3*f-X*derivative f

def Reduced (f g l : K[X]) : Prop :=
  let W := contract 19 (l*g^17)
  (3*W+X*derivative W)*twist g-X*derivative (twist g)*W =
    3*contract 19 (f^2*g^16)*twist g

theorem reduce {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (φ : R →+* K) {F G L : R[X]} (h : Balance 3 2 57 F G L) :
    Reduced (F.map φ) (G.map φ) (L.map φ) := by
  simpa only [Reduced,Nat.cast_ofNat,twist] using
    Balance.contract_multiple (p := 19) (k := 3) (v := 16) φ h (by decide)

theorem twist_ne (h : f ≠ 0) : twist f ≠ 0 :=
  map_ne_zero h

theorem twist_slope (B : K[X]) : twist (slope B) = slope (twist B) := by
  simp only [twist,slope,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_ofNat,
    map_X,derivative_map]

omit [CharP K 19] in
private theorem remove (W G B R : K[X]) (hg : G ≠ 0) (hw : W*B = G)
    (hr : (3*W+X*derivative W)*G-X*derivative G*W = 3*R*G) :
    G*slope B = 3*R*B^2 := by
  apply mul_left_cancel₀ hg
  rw [← hw,derivative_mul] at hr
  rw [← hw,slope]
  linear_combination B^2*hr

theorem Reduced.first (h : Reduced f g l) (hg : g ≠ 0) (hb : g^2 = l*B^19) :
    twist g*twist (slope B) = 3*contract 19 (f^2*g^16)*(twist B)^2 := by
  rw [twist_slope]
  apply remove _ _ _ _ (twist_ne hg) _ h
  unfold twist
  rw [← contract_mul_power (by decide : 19 ≠ 0),mul_right_comm,← hb,
    ← pow_add,show 2+17 = 19 by decide,contract_power (by decide)]

theorem transfer (ha : f^3 = l*A^19) (hb : g^2 = l*B^19) :
    contract 19 (f^2*g^16)*(twist A)^8 =
      contract 19 (f^7)*twist f*(twist B)^8 := by
  have hw : g^2*A^19 = f^3*B^19 := by rw [ha,hb]; ring
  unfold twist
  rw [← Polynomial.map_pow,← Polynomial.map_pow,← contract_mul_power (by decide : 19 ≠ 0),
    ← contract_mul_power (by decide : 19 ≠ 0),← contract_mul_power (by decide : 19 ≠ 0)]
  congr 1
  rw [show f^2*g^16*(A^8)^19 = f^2*(g^2*A^19)^8 by ring,hw]
  ring

def Relation (f A B : K[X]) : Prop :=
  (3*contract 19 (f^7))^2*(twist A)^3*twist B = twist f*(twist (slope B))^2

omit [CharP K 19] in
private theorem cancel (F G A B S R : K[X]) (hf : F ≠ 0) (hb : B ≠ 0)
    (hw : G^2*A^19 = F^3*B^19) (he : G*S*A^8 = 3*R*F*B^10) :
    (3*R)^2*A^3*B = F*S^2 := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 19 hb))
  calc
    _ = (3*R*F*B^10)^2*A^3 := by ring
    _ = G^2*A^19*S^2 := by rw [← he]; ring
    _ = _ := by rw [hw]; ring

theorem Reduced.relation (h : Reduced f g l) (hf : f ≠ 0) (hg : g ≠ 0)
    (hu : B ≠ 0) (ha : f^3 = l*A^19) (hb : g^2 = l*B^19) : Relation f A B := by
  apply cancel _ (twist g) _ _ _ _ (twist_ne hf) (twist_ne hu)
  · unfold twist
    rw [← Polynomial.map_pow,← Polynomial.map_pow,← Polynomial.map_pow,← Polynomial.map_pow,
      ← Polynomial.map_mul,← Polynomial.map_mul,ha,hb,mul_right_comm]
  rw [h.first hg hb]
  linear_combination 3*(twist B)^2*transfer ha hb

end J2.ThreeEightyFour.Half
