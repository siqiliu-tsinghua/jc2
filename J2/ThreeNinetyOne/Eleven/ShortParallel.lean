module

public import J2.ThreeNinetyOne.Eleven.ShortEdgeRows

/-! # Superposition for two pairs with the same scaled difference -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

/-- Two pairs of values with the same reduction and the same scaled
difference. This is preserved by every expression in the response rows. -/
def Parallel (O : ValuationSubring K) (d : K) (p q : K × K) : Prop :=
  ∃ A B, Red O p.1 A ∧ Red O p.2 A ∧ Red O q.1 A ∧ Red O q.2 A ∧
    Red O (d*(p.1-p.2)) B ∧ Red O (d*(q.1-q.2)) B

namespace Parallel

theorem same (ha : Red O a A) (hb : Red O b A) : Parallel O d (a,a) (b,b) :=
  ⟨A,0,ha,ha,hb,hb,by simpa using Red.zero O,by simpa using Red.zero O⟩

theorem step (ha : Red O a A) (hb : Red O b A) (hc : Red O (d*(a-b)) B) :
    Parallel O d (a,b) (a,b) := ⟨_,_,ha,hb,ha,hb,hc,hc⟩

theorem rules (O : ValuationSubring K) (d : K) : Rules (Parallel O d) := by
  constructor
  · exact fun i => same (Red.nat _ i) (Red.nat _ i)
  · rintro p q f g ⟨A,B,ha,hb,hc,he,hu,hv⟩ ⟨U,V,hj,hk,hl,hm,hx,hy⟩
    refine ⟨_,B+V,ha.add hj,hb.add hk,hc.add hl,he.add hm,?_,?_⟩
    · convert hu.add hx using 1
      simp only [Prod.fst_add,Prod.snd_add]
      ring
    convert hv.add hy using 1
    simp only [Prod.fst_add,Prod.snd_add]
    ring
  · rintro p q f g ⟨A,B,ha,hb,hc,he,hu,hv⟩ ⟨U,V,hj,hk,hl,hm,hx,hy⟩
    refine ⟨_,B-V,ha.sub hj,hb.sub hk,hc.sub hl,he.sub hm,?_,?_⟩
    · convert hu.sub hx using 1
      simp only [Prod.fst_sub,Prod.snd_sub]
      ring
    convert hv.sub hy using 1
    simp only [Prod.fst_sub,Prod.snd_sub]
    ring
  rintro p q f g ⟨A,B,ha,hb,hc,he,hu,hv⟩ ⟨U,V,hj,hk,hl,hm,hx,hy⟩
  refine ⟨_,B*U+A*V,ha.mul hj,hb.mul hk,hc.mul hl,he.mul hm,?_,?_⟩
  · convert (hu.mul hj).add (hb.mul hx) using 1
    simp only [Prod.fst_mul,Prod.snd_mul]
    ring
  convert (hv.mul hl).add (he.mul hy) using 1
  simp only [Prod.fst_mul,Prod.snd_mul]
  ring

def join (p q : ℕ → K) (i : ℕ) := (p i,q i)

theorem fst_rules (K : Type*) [Field K] : Rules (fun p : K × K => fun a => p.1 = a) :=
  ⟨fun _ => rfl,fun h g => congrArg₂ (·+·) h g,fun h g => congrArg₂ (·-·) h g,
    fun h g => congrArg₂ (·*·) h g⟩

theorem snd_rules (K : Type*) [Field K] : Rules (fun p : K × K => fun a => p.2 = a) :=
  ⟨fun _ => rfl,fun h g => congrArg₂ (·+·) h g,fun h g => congrArg₂ (·-·) h g,
    fun h g => congrArg₂ (·*·) h g⟩

omit [Field K] in
theorem first (f g : ℕ → K) (n : ℕ) : Match (fun p a => p.1 = a) n (join f g) f :=
  fun _ _ => rfl
omit [Field K] in
theorem second (f g : ℕ → K) (n : ℕ) : Match (fun p a => p.2 = a) n (join f g) g :=
  fun _ _ => rfl

theorem prod (f g h l : K[X]) (hi : i < n) :
    conv (join f.coeff g.coeff) (join h.coeff l.coeff) i = ((f*h).coeff i,(g*l).coeff i) := by
  rw [← conv_eq,← conv_eq]
  apply Prod.ext
  · exact (fst_rules K).times (first _ _ n) (first _ _ n) _ hi
  exact (snd_rules K).times (second _ _ n) (second _ _ n) _ hi

theorem high2_pair (r t : ℕ → K) (hi : i < 10) :
    high2 (join r t) i = (high2 r i,high2 t i) := by
  apply Prod.ext
  · exact (fst_rules K).far2 (first _ _ 49) _ hi
  exact (snd_rules K).far2 (second _ _ 49) _ hi

theorem low2_pair (r t : ℕ → K) (a b c e : K) (hi : i < 49) :
    low2 (join r t) (1,1) (a,b) (c,e) i = (low2 r 1 a c i,low2 t 1 b e i) := by
  apply Prod.ext
  · exact (fst_rules K).second (by decide) (first _ _ 49) rfl rfl rfl _ hi
  exact (snd_rules K).second (by decide) (second _ _ 49) rfl rfl rfl _ hi

theorem high3_pair (r t : ℕ → K) (hi : i < 9) :
    high3 (join r t) i = (high3 r i,high3 t i) := by
  apply Prod.ext
  · exact (fst_rules K).far3 (first _ _ 49) _ hi
  exact (snd_rules K).far3 (second _ _ 49) _ hi

theorem low3_pair (r t : ℕ → K) (a b c e : K) (hi : i < 49) :
    low3 (join r t) (1,1) (a,b) (c,e) i = (low3 r 1 a c i,low3 t 1 b e i) := by
  apply Prod.ext
  · exact (fst_rules K).third (by decide) (first _ _ 49) rfl rfl rfl _ hi
  exact (snd_rules K).third (by decide) (second _ _ 49) rfl rfl rfl _ hi

theorem recover (hx : Parallel O d (a,b) (c,e))
    (hc : Red O (d*c) A) (hy : Red O (d*(b-e)) B) : Red O (d*a) (A+B) := by
  obtain ⟨_,_,_,_,_,_,hu,hv⟩ := hx
  have ht := hu.sub hv
  rw [sub_self] at ht
  have hh := (hc.add hy).add ht
  rw [add_zero] at hh
  convert hh using 1
  dsimp
  ring

end Parallel

end Short

end J2.ThreeNinetyOne.Eleven
