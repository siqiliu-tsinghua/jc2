module

public import J2.OneNinetySix.Residues
public import J2.OneNinetySix.Affine
public import J2.Good.Substitution

/-! # A finite set of coordinates for the reversed chart -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q : Plane K}
  {c d t D E J : K} {l : List ℕ}

def topP : List ℕ := [0,407,342,1,1]
def topQ : List ℕ := [0,0,216,432,964,946,254,1]

def Face (A : ValuationSubring K) (P : Plane K) (l : List ℕ) : Prop :=
  ∀ j < l.length, Red A (entry P 0 j) (l[j]?.getD 0)

structure Point (A : ValuationSubring K) (P Q : Plane K) (c d t D E J : K) : Prop
    extends Table P Q c d t D E J, Fixed P Q where
  hp : Face A P topP
  hq : Face A Q topQ
  hj : Red A J 129

theorem Actual.point [CharZero K] (g : Actual P Q c d t D E J) :
    ∃ (A : ValuationSubring K) (U V : Plane K) (c d t D E J : K),
      CharP (ResidueField A) 1009 ∧ E ≠ 0 ∧ Point A U V c d t D E J := by
  obtain ⟨_,_,_,_,_,_,_,_,s⟩ := g.setup
  obtain ⟨U,V,h,hf⟩ := s.fix
  obtain ⟨A,hA,hb,hz,hr,hs,hu,hv,hw,hj⟩ := h.head_eq.residues
  refine ⟨A,U,V,_,_,_,_,_,_,hA,h.en,h.toTable,hf,?_,?_,hj⟩
  · intro i hi
    change i < 5 at hi
    interval_cases i <;> simp [topP,h.p,h.next,h.left.bottom (by decide : 4*0 < 4),
      Red.zero,Red.one] <;> assumption
  · intro i hi
    change i < 8 at hi
    interval_cases i <;> simp [topQ,h.q,h.right.bottom (by decide : 4*0 < 7),
      h.right.bottom (by decide : 4*1 < 7),Red.zero,Red.one] <;>
      assumption

theorem Face.scale (h : Face A P l) (s : K) : Face A (J2.dilate s 1 1 P) l := by
  intro i hi
  simpa [entry_dilate] using h i hi

theorem Point.scale (g : Point A P Q c d t D E J) (s : K) :
    Point A (J2.dilate s 1 1 P) (J2.dilate s 1 1 Q)
      (c*s^3) (d*s^2) (t*s^4) (D*s^8) (E*s^9) J := by
  have ht := g.toTable.scale s one_ne_zero one_ne_zero one_ne_zero
  simp only [div_one,one_pow,one_mul] at ht
  exact ⟨ht,g.toFixed.scale s,g.hp.scale s,g.hq.scale s,g.hj⟩

abbrev Index := Fin 5 ⊕ (Bool × Fin 7 × Fin 8)

def sample (P Q : Plane K) (c d t D E : K) : Index → K
  | .inl i => match i.val with
    | 0 => c
    | 1 => d
    | 2 => t
    | 3 => D
    | _ => E
  | .inr (tag,i,j) => entry (if tag then Q else P) (i.val+1) j.val

def weight : Index → ℕ
  | .inl i => match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 4
    | 3 => 8
    | _ => 9
  | .inr (_,i,_) => i.val+1

theorem sample_scale (P Q : Plane K) (c d t D E s : K) (i : Index) :
    sample (J2.dilate s 1 1 P) (J2.dilate s 1 1 Q) (c*s^3) (d*s^2) (t*s^4) (D*s^8) (E*s^9) i =
      sample P Q c d t D E i * s^weight i := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i <;> rfl
  all_goals simp [sample,weight,entry_dilate,mul_comm]

end J2.OneNinetySix
