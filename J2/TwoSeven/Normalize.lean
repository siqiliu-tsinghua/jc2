module

public import J2.TwoSeven.Affine
public import J2.Good.Plane
public import J2.Good.Valuation

/-! # A nonzero weighted point over the residue field -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Good IsLocalRing MvPolynomial

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q : Plane K} {h J d : K}
  {U V : Plane (ResidueField A)} {a b : ResidueField A} {e : ℕ} {l : List ℕ}

/-- The first two coordinates are the leading slope and the source parameter.
All other coordinates have positive first exponent. -/
abbrev Index := Bool ⊕ (Bool × Fin 6 × Fin 25)

def sample (P Q : Plane K) (h d : K) : Index → K
  | .inl false => h
  | .inl true => d
  | .inr (tag,i,j) => entry (if tag then Q else P) (i.val+1) j.val

def weight : Index → ℕ
  | .inl false => 1
  | .inl true => 2
  | .inr (_,i,_) => i.val+1

theorem sample_scale (P Q : Plane K) (h d s : K) (i : Index) :
    sample (scale s 1 2 P) (scale s 1 3 Q) (s*h) (d*s^2) i =
      sample P Q h d i * s^weight i := by
  rcases i with (_|_)|⟨(_|_),i,j⟩ <;> simp [sample,weight,scale_entry,mul_comm]

def Reading (P : Plane K) (e : ℕ) (l : List ℕ) : Prop :=
  ∀ i < l.length, entry P 0 (7*e-2*i) = (l[i]?.getD 0 : ℕ)

structure Reduced (P Q : Plane K) (h d : K) : Prop extends Table P Q h 181 d, Fixed P Q where
  left : Reading P 2 headP
  right : Reading Q 3 headQ
  live : ∃ i, sample P Q h d i = 1

theorem Window.integral (g : Window P e h) (hl : Head A P e l) (he : e ≤ 3)
    (hn : 7*e < 2*l.length)
    (hi : ∀ i : Fin 6, ∀ j : Fin 25, entry P (i.val+1) j.val ∈ A) :
    ∃ U, RedPlane A P U := by
  apply RedPlane.of_entry
  intro i j
  by_cases hz : entry P i j = 0
  · rw [hz]
    exact zero_mem _
  obtain ⟨_,_,_,_⟩ := g.support i j hz
  by_cases h₀ : i = 0
  · subst i
    have hj : 7*e-2*((7*e-j)/2) = j := by omega
    have hm := (hl ((7*e-j)/2) (by omega)).mem
    rwa [hj] at hm
  exact (show i-1+1 = i by omega) ▸ hi ⟨i-1,by omega⟩ ⟨j,by omega⟩

theorem Head.read (g : Head A P e l) (hu : RedPlane A P U) : Reading U e l :=
  fun i hi => (hu.coeff _ _).unique (g i hi)

theorem Window.reduce (g : Window P e h) (hu : RedPlane A P U) (hh : Red A h a) :
    Window U e a := by
  constructor
  · intro i j hn
    apply g.support
    intro he
    have h₀ := hu.coeff i j
    rw [he] at h₀
    exact hn (h₀.unique (Red.zero A))
  intro i
  have hm := hu.coeff i (7*e+i)
  rw [g.lead] at hm
  exact hm.unique ((Red.nat A _).mul (hh.pow _))

theorem sample_red (hu : RedPlane A P U) (hv : RedPlane A Q V) (hh : Red A h a)
    (hd : Red A d b) (i : Index) :
    Red A (sample P Q h d i) (sample U V a b i) := by
  rcases i with (_|_)|⟨(_|_),i,j⟩
  · exact hh
  · exact hd
  · exact hu.coeff _ _
  · exact hv.coeff _ _

theorem Fixed.reduce (g : Fixed P Q) (hu : RedPlane A P U) (hv : RedPlane A Q V) : Fixed U V := by
  have hp := hu.coeff 2 0
  have hq := hv.coeff 3 0
  have hx := hv.coeff 1 14
  rw [g.p] at hp
  rw [g.q] at hq
  rw [g.extra] at hx
  exact ⟨hp.unique (Red.zero A),hq.unique (Red.zero A),hx.unique (Red.zero A)⟩

theorem Point.reduce [CharP (ResidueField A) 1009] (g : Point A P Q h J d) (hf : Fixed P Q)
    (hi : ∀ i, sample P Q h d i ∈ A) (hl : ∃ i, sample P Q h d i = 1) :
    ∃ (U V : Plane (ResidueField A)) (a b : ResidueField A), Reduced U V a b := by
  obtain ⟨a,ha⟩ := Red.exists_of_mem (show h ∈ A from hi (.inl false))
  obtain ⟨b,hb⟩ := Red.exists_of_mem (show d ∈ A from hi (.inl true))
  obtain ⟨U,hu⟩ := g.hp.integral g.left (by decide) (by decide)
    (fun i j => hi (.inr (false,i,j)))
  obtain ⟨V,hv⟩ := g.hq.integral g.right (by decide) (by decide)
    (fun i j => hi (.inr (true,i,j)))
  refine ⟨U,V,a,b,⟨g.hp.reduce hu ha,g.hq.reduce hv ha,?_⟩,hf.reduce hu hv,g.left.read hu,
    g.right.read hv,?_⟩
  · have hs := hu.bracket hv 2 3
    rw [g.source] at hs
    exact hs.unique ((RedPlane.constant g.constant).mul (((RedPlane.one A).sub
      ((RedPlane.constant hb).mul ((RedPlane.first A).pow 2))).pow 5))
  obtain ⟨i,he⟩ := hl
  have hr := sample_red hu hv ha hb i
  rw [he] at hr
  exact ⟨i,hr.unique (Red.one A)⟩

theorem Point.normalize [IsAlgClosed K] [CharP (ResidueField A) 1009]
    (g : Point A P Q h J 1) :
    ∃ (U V : Plane (ResidueField A)) (a b : ResidueField A), Reduced U V a b := by
  obtain ⟨P',Q',g',hf⟩ := g.fix
  obtain ⟨s,_,hi,i,he⟩ := Good.weighted A (sample P' Q' h 1) weight
    (by rintro ((_|_)|⟨_,i,_⟩) <;> simp [weight]) ⟨.inl true,one_ne_zero⟩
  apply (g'.scale s).reduce (hf.scale s)
  · intro j
    rw [sample_scale]
    exact hi j
  exact ⟨i,(sample_scale _ _ _ _ _ _).trans he⟩

end J2.TwoSeven
