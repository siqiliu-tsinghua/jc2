module

public import J2.Triple364.Parameter
public import J2.Good.Horner
public import J2.Check.Monic
public import J2.TwoSeven.Specialize

/-! # A common place for the cubic and the three terminal forms at (275,385) -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V W G : Plane K} {f g F S : K[X]} {x₁ x₂ x₃ a b c d e p q r s u v w z J : K} {i j : ℕ}

open Good IsLocalRing Check.Packed Check.Horner Triple364

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def terms : List ℤ := [-34112000,5424000,-342400,10700,-165]

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) terms) := by
  obtain ⟨hm,hd⟩ := monic_degree terms
  apply irreducible_of_no_fixed (by decide : Nat.Prime 7) hm (by rw [hd]; decide)
  intro L _ _ x hx n hn hle
  rw [Check.Packed.monic_eval] at hx
  have hf : Encodes x (monicWord 7 terms) 0 := hx ▸ monic_ok (by decide : 0 < 7) x terms
  rw [hd] at hle
  change n ≤ 2 at hle
  interval_cases n
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 7 1 (monicWord 7 terms) 25786909954 17196712193 67502598
        [(16777216,393986),(256,0)] = true)
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 7 2 (monicWord 7 terms) 8640528644 17179870466 100991232
        [(17180000517,21575630852),(83887104,773),(21474836995,50659589),(16777216,1539),(256,0)] = true)

omit [IsAlgClosed K] in
theorem place (h : Triple364.Angle 1 b c p q r s) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 337 ∧ Red A b 73 ∧ Red A c 297 := by
  obtain ⟨hf,hl,_⟩ := Triple364.solve h
  obtain ⟨A,hA,hb⟩ := at_prime (b := b) (r := 73) (c := 100) (by decide : Nat.Prime 337)
    (by decide) irreducible (by
      norm_num [monicVal,terms]
      norm_num [val,modulus] at hf
      linear_combination -32000*hf) (by decide +kernel)
  have hb' : Red A b 73 := by simpa using hb
  have hp : (337 : ResidueField A) = 0 := CharP.cast_eq_zero _ 337
  refine ⟨A,hA,hb', (red hb' (left 2)).solve (Red.lit A 125) ?_ hl ?_⟩
  · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 337]; decide
  · norm_num [val,left]
    linear_combination 10339985790*hp

def colors : List ℕ := [15,73,103,146,187]

def dye {L : Type*} [CommRing L] (t : L) :=
  val t (left 2)*val t (right 3)

def Color (t : K) := ∃ b c p q r s : K, Triple364.Angle 1 b c p q r s ∧ t = c*s

variable {A : ValuationSubring K}

omit [CharZero K] [IsAlgClosed K] in
theorem split [CharP K 337] (h : val a modulus = 0) :
    ∃ i ∈ colors, a = (i:K) := by
  have hp : (337 : K) = 0 := CharP.cast_eq_zero _ 337
  have hn : (312500 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 337]; decide
  have he : (a-15)*(a-73)*(a-103)*(a-146)*(a-187) = 0 := by
    apply (mul_eq_zero.mp (show 312500*((a-15)*(a-73)*(a-103)*(a-146)*(a-187)) = 0 by
      norm_num [val,modulus] at h
      linear_combination (-484375*a^4 + 93715625*a^3 - 8077164000*a^2 +
        292023760150*a - 2855393239982)*hp - h)).resolve_left hn
  simp only [mul_eq_zero,sub_eq_zero] at he
  simpa [colors,or_assoc] using he

omit [IsAlgClosed K] in
theorem Color.read [CharP (ResidueField A) 337] (h : Color z) :
    ∃ i ∈ colors, Red A (15625*z) (dye (i : ResidueField A)) := by
  obtain ⟨b,c,p,q,r,s,h,rfl⟩ := h
  obtain ⟨hf,hl,_,_,_,hr⟩ := Triple364.solve h
  obtain ⟨t,ht,he⟩ := reduce_root (A := A) hf (by
    change (-312500 : ℤ) + (0 : ResidueField A) * val 0 [515625,-334375,107000,-16950,1066] ≠ 0
    rw [zero_mul,add_zero,Int.cast_neg,Int.cast_ofNat,neg_ne_zero]
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 337]; decide)
  obtain ⟨i,hi,rfl⟩ := split he
  refine ⟨i,hi,?_⟩
  rw [show (15625:K)*(c*s) = val b (left 2)*val b (right 3) by rw [← hl,← hr]; ring]
  exact (red ht _).mul (red ht _)

omit [CharZero K] [IsAlgClosed K] in
theorem cubic_red {h k : ResidueField A} (hb : Red A b h) (hc : Red A c k)
    (hx : a^3+a^2+b*a+c = 0) : ∃ t, Red A a t := by
  by_cases ha : a ∈ A
  · exact Red.exists_of_mem ha
  have hn : a ≠ 0 := fun e => ha (e.symm ▸ A.zero_mem)
  have hi := Red.reciprocal ha
  have hr := (((Red.one A).add hi).add (hb.mul (hi.pow 2))).add (hc.mul (hi.pow 3))
  have hz := hr.of_eq_zero (by field_simp; linear_combination hx)
  simp at hz

def tone {L : Type*} [CommRing L] (b x q : L) :=
  q*x^5*(3*x^2+2*x+b)

omit [CharZero K] [IsAlgClosed K] in
theorem red_tone {h k t : ResidueField A} (hb : Red A b h) (hx : Red A x₁ k) (hu : Red A u t) :
    Red A (tone b x₁ u) (tone h k t) :=
  (hu.mul (hx.pow 5)).mul ((((Red.lit A 3).mul (hx.pow 2)).add ((Red.lit A 2).mul hx)).add hb)

set_option maxRecDepth 8192 in
private theorem disjoint : ∀ i ∈ colors, ∀ j ∈ colors,
    tone (73 : ZMod 337) 17 (dye (i:ZMod 337)) ≠ tone 73 83 (dye (j:ZMod 337)) := by
  decide +kernel

omit [CharZero K] [IsAlgClosed K] in
theorem separate [CharP K 337] (hi : i ∈ colors) (hj : j ∈ colors) :
    tone (73 : K) 17 (dye (i:K)) ≠ tone 73 83 (dye (j:K)) := by
  let : _root_.Fact (Nat.Prime 337) := ⟨by decide⟩
  let φ := ZMod.castHom (dvd_refl 337) K
  have ht := φ.injective.ne (disjoint i hi j hj)
  simpa only [tone,dye,map_mul,map_pow,map_add,map_val,map_natCast,map_ofNat] using ht

omit [IsAlgClosed K] in
theorem Color.compare [CharP (ResidueField A) 337] (hu : Color u)
    (hb : Red A b 73) {t : ResidueField A} (hx : Red A x₁ t)
    (he : tone b x₁ u = w) :
    ∃ i ∈ colors, Red A (15625*w) (tone 73 t (dye (i:ResidueField A))) := by
  obtain ⟨i,hi,hr⟩ := hu.read (A := A)
  refine ⟨i,hi,(red_tone hb hx hr).transport ?_ rfl⟩
  rw [← he,tone,tone]
  ring

omit [IsAlgClosed K] in
theorem incompatible (h : Triple364.Angle 1 b c p q r s)
    (hf : ∀ y : K, y^3+y^2+b*y+c = (y-x₁)*(y-x₂)*(y-x₃))
    (hd : Color d) (he : Color e) (hu : Color u)
    (h₁ : tone b x₁ d = w) (h₂ : tone b x₂ e = w) (h₃ : tone b x₃ u = w) :
    False := by
  obtain ⟨O,hO,hb,hc⟩ := place h
  obtain ⟨a₁,ha₁⟩ := cubic_red hb hc (a := x₁) (by rw [hf]; simp)
  obtain ⟨a₂,ha₂⟩ := cubic_red hb hc (a := x₂) (by rw [hf]; simp)
  obtain ⟨a₃,ha₃⟩ := cubic_red hb hc (a := x₃) (by rw [hf]; simp)
  have aux (m : ℕ) (hm : (m : ResidueField O)^3+(m:ResidueField O)^2+73*m+297 = 0) :
      ∃ i ∈ colors, Red O (15625*w) (tone 73 (m:ResidueField O) (dye (i:ResidueField O))) := by
    have ha := Red.nat O m
    have ht := ((((ha.pow 3).add (ha.pow 2)).add (hb.mul ha)).add hc)
    have hr := ((ha.sub ha₁).mul (ha.sub ha₂)).mul (ha.sub ha₃)
    rw [hf] at ht
    have hs := (hr.unique ht).trans hm
    simp only [mul_eq_zero,sub_eq_zero] at hs
    rcases hs with (h'|h')|h'
    · rw [h']; exact hd.compare hb ha₁ h₁
    · rw [h']; exact he.compare hb ha₂ h₂
    · rw [h']; exact hu.compare hb ha₃ h₃
  have hp : (337 : ResidueField O) = 0 := CharP.cast_eq_zero _ 337
  obtain ⟨i,hi,hi'⟩ := aux 17 (by push_cast; linear_combination 20*hp)
  obtain ⟨j,hj,hj'⟩ := aux 83 (by push_cast; linear_combination 1736*hp)
  apply separate (K := ResidueField O) hi hj
  simpa only [Nat.cast_ofNat] using hi'.unique hj'

end J2.ThreeEightyNine.Triples
