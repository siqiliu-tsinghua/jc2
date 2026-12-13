module

public import J2.GD.Triples.Reduce
public import Mathlib.Algebra.Field.ZMod

/-! # The four split cubics and nonvanishing tests in characteristic 300499 -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples

namespace Finite

set_option maxRecDepth 8192 in
theorem prime : Nat.Prime 300499 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,fun n hn he => ?_⟩
  have ht : (List.range 549).all (fun i => i < 2 || 300499 % i != 0) = true := by decide +kernel
  have hl : n < 549 := lt_of_le_of_lt he (by decide +kernel)
  have hm := List.all_eq_true.mp ht n (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at hm
  exact fun h => (hm.resolve_left (not_lt.mpr hn)) (Nat.mod_eq_zero_of_dvd h)

local instance : Fact (Nat.Prime 300499) := ⟨prime⟩
abbrev F := ZMod 300499

structure Sample where
  a : F
  b : F
  c : F
  d : F
  x : F
  y : F
  z : F

def one : Sample := ⟨286731,23897,183724,279613,175634,131601,7033⟩
def two : Sample := ⟨262808,242326,174800,7375,254849,197423,186418⟩
def three : Sample := ⟨223746,281034,269009,272088,213906,111263,52084⟩
def four : Sample := ⟨128211,53737,93663,41920,298839,269592,204856⟩

def marks : List F := [1,164000,136509]
def nodes (r : Sample) : List F := [r.x,r.y,r.z]

def clean (r : Sample) : Bool :=
  (nodes r).all fun x => (nodes r).all fun y => (nodes r).all fun z =>
    x+y+z+r.a != 1 || marks.all (fun m => obstruction r.d x y z m != 0)

def Valid (r : Sample) : Prop :=
  2*r.b = 14*r.a^2 + 4*r.a - 1 ∧
  10*r.c = 70*r.a^3 + 60*r.a^2 + 25*r.a + 4 ∧
  2*r.d = 6*r.a^2 - 1 ∧
  r.x+r.y+r.z = 1-r.a ∧
  r.x*r.y+r.y*r.z+r.z*r.x = r.b ∧
  r.x*r.y*r.z = r.d-r.c ∧ clean r = true

theorem valid_one : Valid one := by unfold Valid; decide +kernel
theorem valid_two : Valid two := by unfold Valid; decide +kernel
theorem valid_three : Valid three := by unfold Valid; decide +kernel
theorem valid_four : Valid four := by unfold Valid; decide +kernel

variable {K : Type*} [Field K] {a b c d x y z m : K} {r : Sample}

theorem nonzero (φ : F →+* K) {n : ℕ} (hn : (n:F) ≠ 0) : (n:K) ≠ 0 := by
  rw [← map_natCast φ,← map_zero φ]
  exact φ.injective.ne hn

theorem parameters (φ : F →+* K) (h : Shape a b c d) :
    ∃ r : Sample, Valid r ∧ a = φ r.a := by
  let p := one.a
  let q := two.a
  let u := three.a
  let v := four.a
  have he : 320*(p+q+u+v) = -320 ∧
      320*(p*q+p*u+p*v+q*u+q*v+u*v) = 160 ∧
      320*(p*q*u+p*q*v+p*u*v+q*u*v) = -64 ∧ 320*(p*q*u*v) = 11 := by
    unfold p q u v
    decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  replace h₁ := congrArg φ h₁
  replace h₂ := congrArg φ h₂
  replace h₃ := congrArg φ h₃
  replace h₄ := congrArg φ h₄
  simp only [map_mul,map_add,map_neg,map_ofNat] at h₁ h₂ h₃ h₄
  have hn : (320:K) ≠ 0 := nonzero φ (n := 320) (by decide +kernel)
  have hz : (a-φ p)*(a-φ q)*(a-φ u)*(a-φ v) = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination h.quartic - a^3*h₁ + a^2*h₂ - a*h₃ + h₄
  simp only [mul_eq_zero,sub_eq_zero] at hz
  rcases hz with ((h'|h')|h')|h'
  · exact ⟨one,valid_one,h'⟩
  · exact ⟨two,valid_two,h'⟩
  · exact ⟨three,valid_three,h'⟩
  · exact ⟨four,valid_four,h'⟩

theorem offsets (φ : F →+* K) (hv : Valid r) (h : Shape (φ r.a) b c d) :
    b = φ r.b ∧ c = φ r.c ∧ d = φ r.d := by
  obtain ⟨h₁,h₂,h₃,_⟩ := hv
  replace h₁ := congrArg φ h₁
  replace h₂ := congrArg φ h₂
  replace h₃ := congrArg φ h₃
  simp only [map_mul,map_add,map_sub,map_one,map_pow,map_ofNat] at h₁ h₂ h₃
  have h₂' : (2:K) ≠ 0 := nonzero φ (n := 2) (by decide +kernel)
  have h₁' : (10:K) ≠ 0 := nonzero φ (n := 10) (by decide +kernel)
  exact ⟨mul_left_cancel₀ h₂' (h.second.trans h₁.symm),
    mul_left_cancel₀ h₁' (h.third.trans h₂.symm),mul_left_cancel₀ h₂' (h.offset.trans h₃.symm)⟩

theorem roots (φ : F →+* K) (hv : Valid r)
    (h : zeroAt (φ r.a) (φ r.b) (φ r.c) (φ r.d) x = 0) :
    ∃ t ∈ nodes r, x = φ t := by
  obtain ⟨_,_,_,h₁,h₂,h₃,_⟩ := hv
  replace h₁ := congrArg φ h₁
  replace h₂ := congrArg φ h₂
  replace h₃ := congrArg φ h₃
  simp only [map_mul,map_add,map_sub,map_one] at h₁ h₂ h₃
  have he : (x-φ r.x)*(x-φ r.y)*(x-φ r.z) = 0 := by
    unfold zeroAt at h
    linear_combination h - x^2*h₁ + x*h₂ - h₃
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with (hh|hh)|hh
  · exact ⟨r.x,by simp [nodes],hh⟩
  · exact ⟨r.y,by simp [nodes],hh⟩
  · exact ⟨r.z,by simp [nodes],hh⟩

theorem mark (φ : F →+* K) (h : ratio m = 0) : ∃ t ∈ marks, m = φ t := by
  have h₁ := congrArg φ (show (164000:F)+136509 = 10 by decide +kernel)
  have h₂ := congrArg φ (show (164000:F)*136509 = 1 by decide +kernel)
  rw [map_add,map_ofNat φ 10] at h₁
  rw [map_mul,map_one] at h₂
  have he : (m-1)*(m-φ 164000)*(m-φ 136509) = 0 := by
    unfold ratio at h
    linear_combination h - m*(m-1)*h₁ + (m-1)*h₂
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with (hh|hh)|hh
  · exact ⟨1,by simp [marks],by rw [hh,map_one]⟩
  · exact ⟨164000,by simp [marks],hh⟩
  · exact ⟨136509,by simp [marks],hh⟩

theorem no (φ : F →+* K) : ¬ Cancel K := by
  rintro ⟨a,b,c,d,x,y,z,m,h⟩
  obtain ⟨r,hv,rfl⟩ := parameters φ h.toShape
  obtain ⟨rfl,rfl,rfl⟩ := offsets φ hv h.toShape
  obtain ⟨x',hx,rfl⟩ := roots φ hv h.first
  obtain ⟨y',hy,rfl⟩ := roots φ hv h.secondRoot
  obtain ⟨z',hz,rfl⟩ := roots φ hv h.last
  obtain ⟨m',hm,rfl⟩ := mark φ h.branch
  have hw := Witness.transport φ (RingHom.id F) φ.injective _ _ _ _ _ _ _ _ h
  have ht : clean r = true := hv.2.2.2.2.2.2
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht x' hx) y' hy) z' hz
  rw [Bool.or_eq_true,bne_iff_ne] at hh
  have he := List.all_eq_true.mp (hh.resolve_left (not_not.mpr hw.sum)) m' hm
  exact (bne_iff_ne.mp he) hw.vanishes

end Finite

theorem no_cancel {K : Type*} [Field K] [CharZero K] : ¬ Cancel K := by
  intro h
  obtain ⟨R,hp⟩ := Good.over_prime K Finite.prime
  let φ := ZMod.castHom (dvd_refl 300499) (IsLocalRing.ResidueField R)
  exact Finite.no φ (special h R (Finite.nonzero φ (n := 320) (by decide +kernel)))

end J2.GD.Triples
