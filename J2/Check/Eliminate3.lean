module

public import J2.Check.Bezout3

/-! # A determinant obstruction for three equations linear in the second variable -/

@[expose] public section
noncomputable section
namespace J2.Check.Bezout3

variable {K L : Type*} [CommRing K] [CommRing L] {u v : K → K} {f g h : K → K → K}

def Line (f : K → K) : Prop := ∃ a b, ∀ x, f x = a+b*x
def Flat (f : K → K → K) : Prop := ∃ a b c, ∀ x t, f x t = a+b*x+c*t
def Surface (f : K → K → K) : Prop :=
  ∃ a b c d e, ∀ x t, f x t = a+b*x+c*t+d*x^2+e*x*t
def Cross (f : K → K → K) : Prop :=
  ∃ a b c d, ∀ x t, f x t = a+b*x+c*t+d*x*t

theorem Line.id : Line (fun x : K => x) := ⟨0,1,fun x => by ring⟩
theorem Line.const (k : K) : Line (fun _ => k) := ⟨k,0,fun x => by ring⟩
theorem Flat.snd : Flat (fun _ t : K => t) := ⟨0,0,1,fun x t => by ring⟩
theorem Line.flat (h : Line u) : Flat (fun x _ => u x) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,0,fun x t => by simp only [h]; ring⟩
theorem Flat.surface (h : Flat f) : Surface f := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨a,b,c,0,0,fun x t => by simp only [h]; ring⟩

theorem Line.add (h : Line u) (r : Line v) :
    Line (fun x => u x+v x) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨a',b',r⟩ := r
  exact ⟨a+a',b+b',fun x => by simp only [h,r]; ring⟩
theorem Line.sub (h : Line u) (r : Line v) :
    Line (fun x => u x-v x) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨a',b',r⟩ := r
  exact ⟨a-a',b-b',fun x => by simp only [h,r]; ring⟩
theorem Line.scale (h : Line u) (k : K) :
    Line (fun x => k*u x) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨k*a,k*b,fun x => by simp only [h]; ring⟩

theorem Flat.add (h : Flat f) (r : Flat g) :
    Flat (fun x t => f x t+g x t) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨a',b',c',r⟩ := r
  exact ⟨a+a',b+b',c+c',fun x t => by simp only [h,r]; ring⟩
theorem Flat.sub (h : Flat f) (r : Flat g) :
    Flat (fun x t => f x t-g x t) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨a',b',c',r⟩ := r
  exact ⟨a-a',b-b',c-c',fun x t => by simp only [h,r]; ring⟩
theorem Flat.scale (h : Flat f) (k : K) :
    Flat (fun x t => k*f x t) := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨k*a,k*b,k*c,fun x t => by simp only [h]; ring⟩

theorem Surface.add (h : Surface f) (r : Surface g) :
    Surface (fun x t => f x t+g x t) := by
  obtain ⟨a,b,c,d,e,h⟩ := h
  obtain ⟨a',b',c',d',e',r⟩ := r
  exact ⟨a+a',b+b',c+c',d+d',e+e',fun x t => by simp only [h,r]; ring⟩
theorem Surface.sub (h : Surface f) (r : Surface g) :
    Surface (fun x t => f x t-g x t) := by
  obtain ⟨a,b,c,d,e,h⟩ := h
  obtain ⟨a',b',c',d',e',r⟩ := r
  exact ⟨a-a',b-b',c-c',d-d',e-e',fun x t => by simp only [h,r]; ring⟩
theorem Surface.scale (h : Surface f) (k : K) :
    Surface (fun x t => k*f x t) := by
  obtain ⟨a,b,c,d,e,h⟩ := h
  exact ⟨k*a,k*b,k*c,k*d,k*e,fun x t => by simp only [h]; ring⟩

theorem Line.mul (hu : Line u) (hf : Flat f) : Surface (fun x t => u x*f x t) := by
  obtain ⟨a,b,hu⟩ := hu
  obtain ⟨p,q,r,hf⟩ := hf
  exact ⟨a*p,a*q+b*p,a*r,b*q,b*r,fun x t => by simp only [hu,hf]; ring⟩

theorem Flat.cross (hf : Flat f) (k : K) : Cross (fun x t => f x t+k*x*t) := by
  obtain ⟨a,b,c,hf⟩ := hf
  exact ⟨a,b,c,k,fun x t => by simp only [hf]⟩

def eliminate (f g : K → K → K) (x : K) := f x 0*g x 1-f x 1*g x 0

theorem Surface.eliminate_cubic (hf : Surface f) (hg : Cross g) :
    IsCubic (eliminate f g) := by
  obtain ⟨a,b,c,d,e,hf⟩ := hf
  obtain ⟨p,q,r,s,hg⟩ := hg
  refine ⟨⟨a*r-c*p,a*s+b*r-c*q-e*p,b*s+d*r-e*q,d*s⟩,fun x => ?_⟩
  simp only [eliminate,hf,hg,eval]
  ring

theorem eliminate_zero (hf : Surface f) (hg : Cross g)
    {x t : K} (hp : f x t = 0) (hq : g x t = 0) : eliminate f g x = 0 := by
  obtain ⟨a,b,c,d,e,hf⟩ := hf
  obtain ⟨p,q,r,s,hg⟩ := hg
  simp only [eliminate,hf,hg] at hp hq ⊢
  linear_combination (r+s*x)*hp-(c+e*x)*hq

def triple (f g h : K → K → K) := obstruction (eliminate f h) (eliminate g h)

theorem triple_zero (hf : Surface f) (hg : Surface g) (hh : Cross h)
    {x t : K} (hp : f x t = 0) (hq : g x t = 0) (hr : h x t = 0) :
    triple f g h = 0 := common (hf.eliminate_cubic hh) (hg.eliminate_cubic hh)
      (eliminate_zero hf hh hp hr) (eliminate_zero hg hh hq hr)

theorem triple_map (φ : K →+* L) {p q r : L → L → L}
    (hf : ∀ x t, φ (f x t) = p (φ x) (φ t)) (hg : ∀ x t, φ (g x t) = q (φ x) (φ t))
    (hh : ∀ x t, φ (h x t) = r (φ x) (φ t)) :
    φ (triple f g h) = triple p q r := by
  apply map <;> intro x <;> simp [eliminate,hf,hg,hh]

end J2.Check.Bezout3
