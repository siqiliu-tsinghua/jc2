module

public import J2.TripleSeven.Cut
public import J2.Good.Substitution

/-! # Weighted reduction preserving a nonzero coordinate and both normalized faces -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q : Plane K}
  {c d t D E J : K} {U V : Plane (ResidueField A)} {c' d' t' D' E' : ResidueField A}
  {e r s : ℕ} {l : List ℕ}

structure Heads (r s : ℕ) where
  p : List ℕ
  q : List ℕ
  j : ℤ
  ratio : Ratio r s
  hp : r < p.length
  hq : s < q.length
  mp : p[r]?.getD 0 = 1
  mq : q[s]?.getD 0 = 1

variable {H : Heads r s}

def small : Heads 7 12 :=
  ⟨[0,40,0,69,0,1,0,1],[0,0,12,0,2,0,70,0,31,0,33,0,1],11,.inl ⟨rfl,rfl⟩,by decide,by decide,rfl,rfl⟩

def large : Heads 5 14 :=
  ⟨[0,38,0,1,0,1],[0,0,26,0,60,0,47,0,24,0,33,0,32,0,1],63,.inr ⟨rfl,rfl⟩,by decide,by decide,rfl,rfl⟩

def even : Heads 5 14 :=
  ⟨[0,5,0,0,0,1],[0,0,84,0,0,0,63,0,0,0,14,0,0,0,1],-1680,.inr ⟨rfl,rfl⟩,
    by decide,by decide,rfl,rfl⟩

def Face (A : ValuationSubring K) (P : Plane K) (l : List ℕ) : Prop :=
  ∀ j < l.length, Red A (entry P 0 j) (l[j]?.getD 0)

structure Point (H : Heads r s) (A : ValuationSubring K) (P Q : Plane K) (c d t D E J : K) : Prop
    extends Table r s P Q c d t D E J, Fixed r s P Q where
  hp : Face A P H.p
  hq : Face A Q H.q
  hj : Red A J H.j

theorem Face.scale (h : Face A P l) (u : K) : Face A (J2.dilate u 1 1 P) l := by
  intro i hi
  simpa [entry_dilate] using h i hi

theorem Point.scale (g : Point H A P Q c d t D E J) (u : K) :
    Point H A (J2.dilate u 1 1 P) (J2.dilate u 1 1 Q)
      (c*u^5) (d*u^3) (t*u^7) (D*u^14) (E*u^16) J := by
  have ht := g.toTable.scale u one_ne_zero one_ne_zero one_ne_zero
  simp only [div_one,one_pow,one_mul] at ht
  exact ⟨ht,g.toFixed.scale u,g.hp.scale u,g.hq.scale u,g.hj⟩

abbrev Index := Fin 5 ⊕ (Bool × Fin 14 × Fin 15)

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
    | 0 => 5
    | 1 => 3
    | 2 => 7
    | 3 => 14
    | _ => 16
  | .inr (_,i,_) => i.val+1

theorem sample_scale (P Q : Plane K) (c d t D E u : K) (i : Index) :
    sample (J2.dilate u 1 1 P) (J2.dilate u 1 1 Q) (c*u^5) (d*u^3) (t*u^7) (D*u^14) (E*u^16) i =
      sample P Q c d t D E i * u^weight i := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i <;> rfl
  all_goals simp [sample,weight,entry_dilate,mul_comm]

def Reads (P : Plane K) (l : List ℕ) : Prop :=
  ∀ j < l.length, entry P 0 j = (l[j]?.getD 0 : ℕ)

structure Reduced (H : Heads r s) (P Q : Plane K) (c d t D E : K) : Prop
    extends Table r s P Q c d t D E H.j, Fixed r s P Q where
  hp : Reads P H.p
  hq : Reads Q H.q
  live : ∃ i, sample P Q c d t D E i ≠ 0

theorem Shape.integral (g : Shape P e d) (hl : Face A P l) (he : e ≤ 14)
    (hn : e < l.length)
    (hi : ∀ i : Fin 14, ∀ j : Fin 15, entry P (i.val+1) j.val ∈ A) :
    ∃ U, RedPlane A P U := by
  apply RedPlane.of_entry
  intro i j
  by_cases hz : e < i+j
  · rw [entry_zero g.degree (by omega)]; exact zero_mem _
  by_cases h₀ : i = 0
  · subst i
    exact (hl j (by omega)).mem
  exact (show i-1+1 = i by omega) ▸ hi ⟨i-1,by omega⟩ ⟨j,by omega⟩

theorem Face.read (g : Face A P l) (hu : RedPlane A P U) : Reads U l :=
  fun i hi => (hu.coeff _ _).unique (g i hi)

theorem Shape.reduce (g : Shape P e d) (hu : RedPlane A P U)
    (hd : Red A d d') (hn : entry U 0 e ≠ 0) : Shape U e d' := by
  have hx := RedPlane.first A
  have hs : RedPlane A (trim d) (trim d') :=
    (RedPlane.second A).sub ((RedPlane.constant hd).mul (hx.pow 3))
  refine ⟨hu.bound g.degree,?_,(hu.substitute hx hs).bound g.reg,hn⟩
  intro i hi
  apply g.parity
  rw [MvPolynomial.mem_support_iff,← idx_eta i,← entry] at hi ⊢
  exact (hu.coeff _ _).ne hi

theorem Fixed.reduce (g : Fixed r s P Q) (hu : RedPlane A P U) (hv : RedPlane A Q V) :
    Fixed r s U V :=
  ⟨hu.zero_entry g.p,hv.zero_entry g.q,hv.zero_entry g.first,fun h => hv.zero_entry (g.second h)⟩

theorem sample_red (hu : RedPlane A P U) (hv : RedPlane A Q V) (hc : Red A c c')
    (hd : Red A d d') (ht : Red A t t') (hD : Red A D D') (hE : Red A E E') (i : Index) :
    Red A (sample P Q c d t D E i) (sample U V c' d' t' D' E' i) := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i
    · exact hc
    · exact hd
    · exact ht
    · exact hD
    · exact hE
  · exact hu.coeff _ _
  · exact hv.coeff _ _

theorem Point.reduce (g : Point H A P Q c d t D E J)
    (hi : ∀ i, sample P Q c d t D E i ∈ A) (hl : ∃ i, sample P Q c d t D E i = 1) :
    ∃ (U V : Plane (ResidueField A)) (a b v F G : ResidueField A), Reduced H U V a b v F G := by
  obtain ⟨a,ha⟩ := Red.exists_of_mem (show c ∈ A from hi (.inl 0))
  obtain ⟨b,hb⟩ := Red.exists_of_mem (show d ∈ A from hi (.inl 1))
  obtain ⟨v,hv⟩ := Red.exists_of_mem (show t ∈ A from hi (.inl 2))
  obtain ⟨F,hF⟩ := Red.exists_of_mem (show D ∈ A from hi (.inl 3))
  obtain ⟨G,hG⟩ := Red.exists_of_mem (show E ∈ A from hi (.inl 4))
  have hh := H.ratio
  unfold Ratio at hh
  obtain ⟨U,hU⟩ := g.left.integral g.hp (by omega) H.hp (fun i j => hi (.inr (false,i,j)))
  obtain ⟨V,hV⟩ := g.right.integral g.hq (by omega) H.hq (fun i j => hi (.inr (true,i,j)))
  have hP := g.hp.read hU
  have hQ := g.hq.read hV
  refine ⟨U,V,a,b,v,F,G,⟨g.left.reduce hU hb ?_,g.right.reduce hV hb ?_,?_⟩,
    g.toFixed.reduce hU hV,hP,hQ,?_⟩
  · rw [hP r H.hp,H.mp,Nat.cast_one]; exact one_ne_zero
  · rw [hQ s H.hq,H.mq,Nat.cast_one]; exact one_ne_zero
  · have hs := hU.bracket hV r s
    rw [g.source] at hs
    have hx := RedPlane.first A
    have hr : RedPlane A (motion t c d) (motion v a b) :=
      (((RedPlane.second A).sub ((RedPlane.constant hv).mul (hx.pow 7))).add
        ((RedPlane.constant ha).mul (hx.pow 5))).add ((RedPlane.constant hb).mul (hx.pow 3))
    exact hs.unique ((RedPlane.constant g.hj).mul
      (((hr.pow 2).add ((RedPlane.constant hF).mul (hx.pow 14))).add
        ((RedPlane.constant hG).mul (hx.pow 16))))
  obtain ⟨i,he⟩ := hl
  have hr := sample_red hU hV ha hb hv hF hG i
  rw [he] at hr
  exact ⟨i,by rw [hr.unique (Red.one A)]; exact one_ne_zero⟩

theorem Point.normalize [IsAlgClosed K] (g : Point H A P Q c d t D E J) (hn : E ≠ 0) :
    ∃ (U V : Plane (ResidueField A)) (a b v F G : ResidueField A), Reduced H U V a b v F G := by
  obtain ⟨s,_,hi,i,he⟩ := Good.weighted A (sample P Q c d t D E) weight
    (by rintro (i|⟨_,i,_⟩); · fin_cases i <;> decide
        exact Nat.succ_pos _) ⟨.inl 4,hn⟩
  apply (g.scale s).reduce
  · intro j
    rw [sample_scale]
    exact hi j
  exact ⟨i,(sample_scale _ _ _ _ _ _ _ _ _).trans he⟩

end J2.TripleSeven
