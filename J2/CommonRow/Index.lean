module

public import J2.CommonRow.Select
public import J2.Poles.Face
public import J2.Cluster.Normalized

/-! # Descent of a common nonintegral index to every heavy child -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s D H d t u n i j k l a b m : ℕ} {z p q J : K}
    {F : ℕ → Plane K → Plane K → Plane K} {c : ℕ}
    {B e N : ℕ} {A : Plane K}

/-- A common index on a face. The witness is retained so it can be used
simultaneously on different translated charts of the same pair. -/
structure Index (r s D n : ℕ) (P Q : Plane K) (f : K[X]) (i : ℕ) : Prop where
  pos : 0 < i
  bound : i ≤ n
  primitive : i < n → ¬ D ∣ i
  witness : ∃ F g, Expansion r s F ∧ First (F D P Q) i g ∧ Law D (r*s*D) n f i g

theorem Index.dvd (hi : Index r s D n P Q f i) (h : i < n) (z : K) :
    D ∣ i*f.rootMultiplicity z := by
  obtain ⟨_,_,_,_,hl⟩ := hi.witness
  exact (Nat.dvd_add_right (dvd_mul_right D _)).mp
    ((hl.orders h z).symm ▸ dvd_mul_of_dvd_left (dvd_mul_left D (r*s)) _)

theorem Index.last (hi : Index r s D n P Q f i) (hz : D.Coprime (f.rootMultiplicity z)) :
    i = n := by
  refine hi.bound.eq_or_lt.resolve_right fun hl => hi.primitive hl ?_
  exact hz.dvd_of_dvd_mul_right (hi.dvd hl z)

theorem ratio (cut : Cut r s D c k a b d e) (hh : D < c*k) :
    D*((r+s)*d-e) < ((r+s)*D-c)*d := by
  have he : c*d < D*e := by
    have ht := Nat.mul_lt_mul_of_pos_left hh cut.ap
    linear_combination ht + c*cut.weight - D*cut.source
  rw [Nat.mul_sub,Nat.sub_mul,show D*((r+s)*d) = (r+s)*D*d by ring]
  have hm := Nat.mul_le_mul_left D cut.bound
  rw [show D*((r+s)*d) = (r+s)*D*d by ring] at hm
  omega

variable [CharZero K] [IsAlgClosed K]

theorem index (h : Face r s D c B P Q f J) (hz : 0 < f.rootMultiplicity z)
    (hl : f.rootMultiplicity z < B) :
    ∃ i, Index r s D ((r+s)*D-c) P Q f i := by
  obtain ⟨_,hcl⟩ := h.clock
  have hd : Column r s D ((r+s)*D-c) P Q f := by
    refine ⟨Nat.zero_lt_of_lt h.left,h.dp,Nat.sub_lt (hcl.pos.trans_le h.bound) hcl.pos,h.monic.ne_zero,
      ⟨z,hz,by rwa [h.degree]⟩,⟨1,one_ne_zero,by rw [map_one,one_mul,h.first]⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.second]⟩,J,h.jn,h.equation⟩
  obtain ⟨F,i,g,ef,ht,hw,hi,hp⟩ := hd.select h.left (h.left.trans h.right)
    h.coprime h.first h.second
  exact ⟨i,hi,hw.bound,hp,F,g,ef,ht,hw⟩

theorem Index.descend (hi : Index r s D n P Q f i) (hz : f.rootMultiplicity z = k)
    (path : Shifts r s c k (center z P) (center z Q) U V)
    (hb : 0 < b) (hd : b*D = a*k+d) (hr : D*N < n*d)
    (hp : Bound (inward a b) U (-((a:ℤ)*↑(r*k:ℕ))))
    (hq : Bound (inward a b) V (-((a:ℤ)*↑(s*k:ℕ))))
    (hh : Column r s d N (focus a b (r*k) U) (focus a b (s*k) V) h)
    (hk : h.natDegree = k) :
    i < n ∧ ∃ j, i*d = D*j ∧ Index r s d N (focus a b (r*k) U) (focus a b (s*k) V) h j := by
  obtain ⟨F,g,ef,et,hl⟩ := hi.witness
  obtain ⟨j,G,eg⟩ := hh.exists_first ef
  have he := hh.law ef eg
  have ht := ef.shifts (ef.center et z) path
  obtain ⟨hm,hm'⟩ := transport hb hd hz hk ht eg (ef.focus hd hp hq) hl he
  have hi' : i < n := lt_of_mul_lt_mul_right
    (hm.trans_lt ((Nat.mul_le_mul_left D he.bound).trans_lt hr)) (Nat.zero_le d)
  have eq := hm' hi'
  have hj : 0 < j := Nat.pos_of_mul_pos_left (eq ▸ Nat.mul_pos hi.pos hh.dp : 0 < D*j)
  refine ⟨hi',j,eq,hj,he.bound,fun _ hdiv => hi.primitive hi' ?_,F,G,ef,eg,he⟩
  obtain ⟨m,rfl⟩ := hdiv
  refine ⟨m,Nat.eq_of_mul_eq_mul_right hh.dp ?_⟩
  rw [eq]
  ring

theorem Index.split {w : K}
    (hi : Index r s D ((r+s)*D-c) P Q f i) (hz : f.rootMultiplicity z = k)
    (path : Shifts r s c k (center z P) (center z Q) U V) (h : Chart U V r s D c k)
    (t : Tie U V r s k a b) (cut : Cut r s D c k a b d e) (sp : Split U V A r s k a b)
    (hw : 0 < (col A).rootMultiplicity w) (hl : (col A).rootMultiplicity w < k) :
    i < (r+s)*D-c ∧ ∃ j, i*d = D*j ∧
      Index r s d ((r+s)*d-e) (focus a b (r*k) U) (focus a b (s*k) V) (GD.unitLeading (col A)) j := by
  obtain ⟨hm,hd,hp,hq⟩ := sp.normalized t
  have ho := GD.unit_order (sp.col_ne t.bp) w
  exact hi.descend hz path t.bp (cut.weight.symm.trans (add_comm _ _)) (ratio cut h.heavy)
    t.first t.second ⟨h.rp,cut.dp,Nat.sub_lt (cut.ep.trans_le cut.bound) cut.ep,hm.ne_zero,
      ⟨w,by rwa [ho],by rwa [ho,hd]⟩,hp,hq,Cluster.source h t cut⟩ hd

/-- A root of order prime to the child level forces the exact parent
index. Multiple such descendants must prescribe the same ratio. -/
theorem Index.exact_of_split {w : K}
    (hi : Index r s D ((r+s)*D-c) P Q f i) (hz : f.rootMultiplicity z = k)
    (path : Shifts r s c k (center z P) (center z Q) U V) (h : Chart U V r s D c k)
    (t : Tie U V r s k a b) (cut : Cut r s D c k a b d e) (sp : Split U V A r s k a b)
    (hw : 0 < (col A).rootMultiplicity w) (hl : (col A).rootMultiplicity w < k)
    (hc : d.Coprime ((col A).rootMultiplicity w)) :
    i*d = D*((r+s)*d-e) := by
  obtain ⟨_,j,he,hj⟩ := hi.split hz path h t cut sp hw hl
  rwa [hj.last (z := w) (by rwa [GD.unit_order (sp.col_ne t.bp)])] at he

end J2.CommonRow
