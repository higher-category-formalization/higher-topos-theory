module

public import HigherToposTheory.Chapter1.FiniteSimplicialApproximation
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finite cell attachment assembly and finite-family serialization

This module assembles the topological gluing (`AttachmentHomotopy`), finite poset
mapping-cylinder cone attachment (`FinitePosetAttachment`), order-complex cone
homeomorphism (`PosetRealizationGeometry.ConePair`), and iterated barycentric
simplicial approximation (`FiniteSimplicialApproximation`) into an inductive
construction of finite poset simplicial models for finite sequential cell
presentations.

* `attach_continuous` replaces a single positive-dimensional continuous attaching
  map into a homotopy-modeled space by an explicit finite poset attachment,
  retaining the comparison homotopy and old-skeleton restriction.
* `zero_cell` handles zero-dimensional cell attachments separately.
* `FiniteFamily.serialHomeo` and `FiniteFamily.pushout_batch` serialize arbitrary
  finite simultaneous cell attachments without requiring injectivity of attaching maps.
* `Model.presentation` inducts from an empty space across any finite sequence of
  marked attachment stages.

This supplies the induction engine for the converse direction of
[HTT Example 1.2.14.2, p. 49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet Convexity Metric Set Topology
open scoped MonoidalCategory Classical

universe u

namespace HigherToposTheory
namespace FiniteCellAssembly

open AttachmentHomotopy FinitePosetAttachment PosetRealizationGeometry
open FiniteSimplicialApproximation StarRealization FaceComparison

noncomputable section

section Reframe

variable {A B U Z A' B' Y : TopCat.{u}} {i : A ⟶ B} {f : A ⟶ U} {l : U ⟶ Z} {r : B ⟶ Z}
variable (sq : IsPushout f i l r) (ea : A ≃ₜ A') (eb : B ≃ₜ B') (j : C(A', B'))
variable (pair : ∀ a, eb (i a) = j (ea a))

abbrev adjusted : C(A', U) := f.hom.comp (ea.symm : C(A', A))

include sq pair in
theorem reframed :
    IsPushout (TopCat.ofHom (adjusted (f := f) ea)) (TopCat.ofHom j) l
      ((TopCat.isoOfHomeo eb).inv ≫ r) := by
  refine sq.of_iso (TopCat.isoOfHomeo ea) (Iso.refl _) (TopCat.isoOfHomeo eb) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · ext x; exact (congrArg f (ea.symm_apply_apply x)).symm
  · ext x; exact pair x
  · simp
  · ext x; exact (congrArg r (eb.symm_apply_apply x)).symm

theorem he_homeo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HE (e : C(X, Y)) := by
  refine ⟨(e.symm : C(_, _)), ?_, ?_⟩
  · have he : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X :=
      ContinuousMap.ext (fun x => e.symm_apply_apply x)
    rw [he]
  · have he : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y :=
      ContinuousMap.ext (fun x => e.apply_symm_apply x)
    rw [he]

include sq eb pair in
theorem assemble (p : C(U, Y)) (hp : HE p) (g : C(A', Y)) (hep : HEP j)
    (H : (p.comp f.hom).Homotopy (g.comp (ea : C(A, A')))) :
    ∃ k : C(Z, PO j g), HE k ∧ ∀ x, k (l x) = left j g (p x) := by
  let sf := reframed sq ea eb j pair
  let h := TopCat.homeoOfIso sf.isoPushout
  have hg : (g.comp (ea : C(A, A'))).comp (ea.symm : C(A', A)) = g := by
    ext x; exact congrArg g (ea.apply_symm_apply x)
  have ht := H.compContinuousMap (ea.symm : C(A', A))
  rw [hg] at ht
  obtain ⟨m, hm, hr⟩ := replace_cell j (adjusted (f := f) ea) hep p hp g ht
  refine ⟨m.comp (h : C(_, _)), he_comp (he_homeo h) hm, fun x => ?_⟩
  change m (sf.isoPushout.hom (l x)) = _
  exact (congrArg m (CategoryTheory.ConcreteCategory.congr_hom sf.inl_isoPushout_hom x)).trans (hr x)

end Reframe

section OneCell

variable {P Q E : Type u} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q] [Fintype E]

/-- Inclusion of the `l_∞` unit sphere into the `l_∞` closed unit ball. -/
abbrev sphInc : C(ConePair.Sphere E, ConePair.Disk E) :=
  ⟨fun a => ⟨a.val, Metric.sphere_subset_closedBall a.property⟩,
    continuous_subtype_val.subtype_mk _⟩

abbrev domMap (m : P →o Q) := (toTop.map (nerveMap m.monotone.functor)).hom

variable {Y : TopCat.{u}}

theorem poset_cell_marked (m : P →o Q) (e : G (nerve P) ≃ₜ ConePair.Sphere E)
    (eb : G (nerve (WithTop P)) ≃ₜ ConePair.Disk E)
    (hpair : ∀ x, eb (toTop.map (nerveMap (coneSource (P := P)).monotone.functor) x) = sphInc (e x))
    (p : C(G (nerve Q), Y)) (hp : HE p) (g : C(ConePair.Sphere E, Y)) (hj : HEP (sphInc (E := E)))
    (hr : HE ((toTop.map (R m)).hom))
    (H : (p.comp (domMap m)).Homotopy (g.comp (e : C(_, _)))) :
    (nerve (Obj m)).Finite ∧ ∃ k : C(G (nerve (Obj m)), PO sphInc g), HE k ∧
      ∀ y : G (nerve Q),
        k (toTop.map (nerveMap (cylToObj m).monotone.functor) (toTop.map (J m) y)) =
          left sphInc g (p y) := by
  let _ : Fintype (WithTop P) := inferInstanceAs (Fintype (Option P))
  let pc := p.comp (toTop.map (R m)).hom
  have edge : pc.comp (toTop.map (nerveMap (ICyl m).monotone.functor)).hom = p.comp (domMap m) := by
    ext x; apply congrArg p
    change toTop.map (R m) (toTop.map _ x) = _
    rw [← toTop.map_comp_apply, IJ]
  have HM : (pc.comp (toTop.map (nerveMap (ICyl m).monotone.functor)).hom).Homotopy
      (g.comp (e : C(_, _))) := edge ▸ H
  have hh := assemble (A' := TopCat.of (ConePair.Sphere E)) (B' := TopCat.of (ConePair.Disk E))
    (Y := Y) (realized_square m) e eb sphInc hpair pc (he_comp hr hp) g hj HM
  obtain ⟨k, hk, hd⟩ := hh
  refine ⟨finite_model m, k, hk, fun y => ?_⟩
  rw [hd]
  apply congrArg (fun z => left sphInc g (p z))
  change toTop.map (R m) (toTop.map (J m) y) = y
  rw [← toTop.map_comp_apply, JR, toTop.map_id]; rfl

theorem poset_cell [Nonempty P] (m : P →o Q) (e : G (nerve P) ≃ₜ ConePair.Sphere E)
    (p : C(G (nerve Q), Y)) (hp : HE p) (g : C(ConePair.Sphere E, Y)) (hj : HEP (sphInc (E := E)))
    (H : (p.comp (domMap m)).Homotopy (g.comp (e : C(_, _)))) :
    (nerve (Obj m)).Finite ∧ ∃ k : C(G (nerve (Obj m)), PO sphInc g), HE k ∧
      ∀ y : G (nerve Q),
        k (toTop.map (nerveMap (cylToObj m).monotone.functor) (toTop.map (J m) y)) =
          left sphInc g (p y) :=
  poset_cell_marked m e (ConePair.nerveDisk e)
    (fun x => Subtype.ext (ConePair.nerveDisk_base e x)) p hp g hj (realizeProjection_he m) H

end OneCell

section AttachContinuous

variable {V W E : Type u} [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W]
variable {K : Set (Finset V)} {L : Set (Finset W)} {Y : TopCat.{u}}

/-- Construct a finite poset simplicial model for attaching a single positive-dimensional
disk along an arbitrary continuous attaching map `g : Sphere E → Y`. -/
theorem attach_continuous [Nonempty (ConePair.Sphere E)] (a : Realize K ≃ₜ ConePair.Sphere E)
    (old : C(Realize L, Y)) (hold : HE old) (g : C(ConePair.Sphere E, Y))
    (hep : HEP (sphInc (E := E))) :
    ∃ n : ℕ, let T := Mesh.levels K (n + 1)
      ∃ m : Faces T.cells →o Faces L, (nerve (Obj m)).Finite ∧
        ∃ F : C(G (nerve (Obj m)), PO sphInc g), HE F ∧
          ∀ y : G (nerve (Faces L)),
            F (toTop.map (nerveMap (cylToObj m).monotone.functor) (toTop.map (J m) y)) =
              left sphInc g (old (Layers.nerveBaryHomeo y)) := by
  obtain ⟨back, hbo, hob⟩ := hold
  let f := back.comp (g.comp (a : C(Realize K, ConePair.Sphere E)))
  obtain ⟨n, l, hl, ⟨H⟩⟩ := Mesh.finite_nerve_approximation f
  let T := Mesh.levels K (n + 1)
  let m : Faces T.cells →o Faces L := imageFace l hl
  let eu : G (nerve (Faces T.cells)) ≃ₜ Realize K := Layers.nerveBaryHomeo.trans T.chart.e
  let ea := eu.trans a
  let er : G (nerve (Faces L)) ≃ₜ Realize L := Layers.nerveBaryHomeo
  let p := old.comp (er : C(G (nerve (Faces L)), Realize L))
  have hp := he_comp (he_homeo er) (show HE old from ⟨back, hbo, hob⟩)
  let _ : Nonempty (Faces T.cells) :=
    ((nerveHomeo (ea.symm (Classical.arbitrary (ConePair.Sphere E)))).val).nonempty
  have hsub : (p.comp (domMap m)).Homotopic
      (old.comp (f.comp (eu : C(G (nerve (Faces T.cells)), Realize K)))) :=
    (ContinuousMap.Homotopic.refl old).comp ⟨H.symm⟩
  have ht : (p.comp (domMap m)).Homotopic
      (g.comp (ea : C(G (nerve (Faces T.cells)), ConePair.Sphere E))) :=
    hsub.trans
      (hob.comp (ContinuousMap.Homotopic.refl
        (g.comp (ea : C(G (nerve (Faces T.cells)), ConePair.Sphere E)))))
  obtain ⟨Hs⟩ := ht
  exact ⟨n, m, poset_cell m ea p hp g hep Hs⟩

end AttachContinuous

section ZeroCell

variable {P Q E : Type u} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q] [Fintype E]

theorem emptySphere (E : Type u) [Fintype E] [IsEmpty E] : IsEmpty (ConePair.Sphere E) := by
  refine ⟨fun x => ?_⟩
  have h := x.property
  have hx : x.val = 0 := Subsingleton.elim _ _
  simp [mem_sphere, hx] at h

def emptyBase [IsEmpty P] [IsEmpty E] : G (nerve P) ≃ₜ ConePair.Sphere E := by
  let _ := ConePair.zeroNerveBoundary (P := P)
  let _ := emptySphere E
  exact { toFun := isEmptyElim, invFun := isEmptyElim,
          left_inv := isEmptyElim, right_inv := isEmptyElim,
          continuous_toFun := continuous_of_discreteTopology,
          continuous_invFun := continuous_of_discreteTopology }

def emptyBall [IsEmpty P] [IsEmpty E] : G (nerve (WithTop P)) ≃ₜ ConePair.Disk E := by
  let _ : Fintype (WithTop P) := inferInstanceAs (Fintype (Option P))
  apply nerveHomeo.trans
  exact { toFun := fun _ => ⟨0, by simp [mem_closedBall]⟩, invFun := fun _ => ConePair.apex,
          left_inv := fun x => (ConePair.empty_cone x).symm,
          right_inv := fun _ => Subsingleton.elim _ _,
          continuous_toFun := continuous_const, continuous_invFun := continuous_const }

theorem empty_hep [IsEmpty E] : HEP (sphInc (E := E)) := by
  let _ := emptySphere E
  intro Y b h h0
  exact ⟨b.comp ContinuousMap.snd, fun _ => rfl, fun _ a => isEmptyElim a⟩

omit [Fintype P] [Fintype Q] in
theorem empty_proj [IsEmpty P] (m : P →o Q) : HE (toTop.map (R m)).hom := by
  have hobj (z : cylinder m) : JCyl m (projCyl m z) = z := by
    obtain ⟨z, hz⟩ := z
    cases z with
    | src p => exact ((inferInstance : IsEmpty P).false p).elim
    | dst q => rfl
    | apex => exact (hz rfl).elim
  have hr : R m ≫ J m = 𝟙 _ := by ext d z j; exact congrArg Subtype.val (hobj (z.obj j))
  refine ⟨(toTop.map (J m)).hom, ?_, ?_⟩
  · have he : (toTop.map (J m)).hom.comp (toTop.map (R m)).hom = ContinuousMap.id _ := by
      ext x; change toTop.map _ (toTop.map _ x) = x
      rw [← toTop.map_comp_apply, hr, toTop.map_id]; rfl
    rw [he]
  · have he : (toTop.map (R m)).hom.comp (toTop.map (J m)).hom = ContinuousMap.id _ := by
      ext x; change toTop.map _ (toTop.map _ x) = x
      rw [← toTop.map_comp_apply, JR, toTop.map_id]; rfl
    rw [he]

variable {Y : TopCat.{u}}

theorem zero_cell [IsEmpty P] [IsEmpty E] (m : P →o Q) (p : C(G (nerve Q), Y)) (hp : HE p)
    (g : C(ConePair.Sphere E, Y)) :
    (nerve (Obj m)).Finite ∧ ∃ k : C(G (nerve (Obj m)), PO sphInc g), HE k ∧
      ∀ y : G (nerve Q),
        k (toTop.map (nerveMap (cylToObj m).monotone.functor) (toTop.map (J m) y)) =
          left sphInc g (p y) := by
  let _ := ConePair.zeroNerveBoundary (P := P)
  let e := emptyBase (P := P) (E := E)
  let b := emptyBall (P := P) (E := E)
  apply poset_cell_marked m e b (fun x => isEmptyElim x) p hp g empty_hep (empty_proj m)
  have h : (p.comp (domMap m)) = g.comp (e : C(G (nerve P), ConePair.Sphere E)) := by
    ext x; exact isEmptyElim x
  rw [h]
  exact ContinuousMap.Homotopy.refl _

end ZeroCell

section Carriers

def proper (V : Type u) [Fintype V] : Set (Finset V) := {s | s ≠ Finset.univ}

theorem proper_iff {V : Type u} [Fintype V] (w : StdSimplex ℝ V) :
    w ∈ carrier (proper V) ↔ ∃ i, w.weights i = 0 := by
  classical
  constructor
  · rintro ⟨t, ht, hw⟩
    by_contra! h
    apply ht
    apply Finset.eq_univ_of_forall
    exact fun i => hw (Finsupp.mem_support_iff.mpr (h i))
  · rintro ⟨i, hi⟩
    refine ⟨Finset.univ.erase i, ?_, ?_⟩
    · intro h
      have hm : i ∈ Finset.univ.erase i := by rw [h]; exact Finset.mem_univ _
      exact Finset.notMem_erase i _ hm
    · intro j hj
      apply Finset.mem_erase.mpr
      exact ⟨fun e => (Finsupp.mem_support_iff.mp hj) (e ▸ hi), Finset.mem_univ _⟩

def properBoundary (V : Type u) [Fintype V] :
    Realize (proper V) ≃ₜ {w : StdSimplex ℝ V // ∃ j, w.weights j = 0} :=
  { toFun := fun x => ⟨x.val, (proper_iff _).mp x.property⟩,
    invFun := fun x => ⟨x.val, (proper_iff _).mpr x.property⟩,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl,
    continuous_toFun := continuous_subtype_val.subtype_mk _,
    continuous_invFun := continuous_subtype_val.subtype_mk _ }

def chains (P : Type u) [PartialOrder P] : Set (Finset P) :=
  {s | IsChain (· < ·) (s : Set P)}

def chainNerve (P : Type u) [PartialOrder P] [Fintype P] :
    Realize (chains P) ≃ₜ G (nerve P) := by
  let h : Realize (chains P) ≃ₜ Coords P :=
    { toFun := fun x => ⟨x.val, (chain_carrier _).mpr x.property⟩,
      invFun := fun x => ⟨x.val, (chain_carrier _).mp x.property⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := continuous_subtype_val.subtype_mk _,
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact h.trans nerveHomeo.symm

end Carriers

namespace FiniteFamily

section Basics

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {X Y : TopCat.{u}}
  {J K : Type u} (i : C(A, B)) (f : J → C(A, X))

abbrev sigInc : C((Σ _ : J, A), (Σ _ : J, B)) :=
  ⟨fun z => ⟨z.1, i z.2⟩, continuous_sigma fun _ => continuous_sigmaMk.comp i.continuous⟩

abbrev sigMap : C((Σ _ : J, A), X) :=
  ⟨fun z => f z.1 z.2, continuous_sigma fun j => (f j).continuous⟩

abbrev Total := PO (sigInc (J := J) i) (sigMap f)
abbrev base := left (sigInc (J := J) i) (sigMap f)

def cell (j : J) : C(B, Total i f) :=
  (right (sigInc (J := J) i) (sigMap f)).comp (ContinuousMap.sigmaMk (X := fun _ : J => B) j)

theorem rel (j : J) (a : A) : base i f (f j a) = cell i f j (i a) :=
  seam (sigInc (J := J) i) (sigMap f) ⟨j, a⟩

def desc (p : C(X, Y)) (q : J → C(B, Y)) (h : ∀ j a, p (f j a) = q j (i a)) :
    C(Total i f, Y) :=
  glue p (sigMap q) (fun z => h z.1 z.2)

@[simp] theorem desc_base (p : C(X, Y)) (q : J → C(B, Y)) (h) (x : X) :
    desc i f p q h (base i f x) = p x := glue_l _ _ _ _

@[simp] theorem desc_cell (p : C(X, Y)) (q : J → C(B, Y)) (h) (j : J) (b : B) :
    desc i f p q h (cell i f j b) = q j b := glue_r _ _ _ _

theorem ext_total (p q : C(Total i f, Y))
    (h : ∀ x, p (base i f x) = q (base i f x))
    (k : ∀ j b, p (cell i f j b) = q (cell i f j b)) : p = q :=
  glue_ext _ _ h (fun z => k z.1 z.2)

def reindex (g : K → C(A, X)) (e : J → K) (he : ∀ j, f j = g (e j)) :
    C(Total i f, Total i g) :=
  desc i f (base i g) (fun j => cell i g (e j))
    (fun j a => (congrArg (fun q : C(A, X) => base i g (q a)) (he j)).trans (rel i g (e j) a))

@[simp] theorem reindex_base (g : K → C(A, X)) (e : J → K) (he) (x : X) :
    reindex i f g e he (base i f x) = base i g x := desc_base _ _ _ _ _ _

@[simp] theorem reindex_cell (g : K → C(A, X)) (e : J → K) (he) (j : J) (b : B) :
    reindex i f g e he (cell i f j b) = cell i g (e j) b := desc_cell _ _ _ _ _ _ _

def reindexHomeo (g : K → C(A, X)) (e : J ≃ K) (he : ∀ j, f j = g (e j)) :
    Total i f ≃ₜ Total i g := by
  let u := reindex i f g e he
  let v := reindex i g f e.symm
    (fun j => (congrArg g (e.apply_symm_apply j)).symm.trans (he (e.symm j)).symm)
  refine ⟨⟨u, v, ?_, ?_⟩, u.continuous, v.continuous⟩
  · have h : v.comp u = ContinuousMap.id _ := by
      apply ext_total i f <;> intros <;> simp [u, v]
    exact fun x => DFunLike.congr_fun h x
  · have h : u.comp v = ContinuousMap.id _ := by
      apply ext_total i g <;> intros <;> simp [u, v]
    exact fun x => DFunLike.congr_fun h x

def emptyHomeo [IsEmpty J] : Total i f ≃ₜ X := by
  let d := desc i f (ContinuousMap.id _) (fun j => isEmptyElim j) (fun j => isEmptyElim j)
  refine ⟨⟨d, base i f, ?_, ?_⟩, d.continuous, (base i f).continuous⟩
  · have h : (base i f).comp d = ContinuousMap.id _ := by
      apply ext_total i f
      · intro x; simp [d]
      · intro j; exact isEmptyElim j
    exact fun x => DFunLike.congr_fun h x
  · exact fun _ => desc_base _ _ _ _ _ _

end Basics

section Serial

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {X : TopCat.{u}} {J : Type u}
variable (i : C(A, B)) (f : Option J → C(A, X))

abbrev rest := fun j : J => f (some j)
abbrev last := (base i (rest f)).comp (f none)
abbrev Before := Total i (rest f)
abbrev After := PO i (last i f)

def serialTo : C(After i f, Total i f) :=
  glue (reindex i (rest f) f some (fun _ => rfl)) (cell i f none) (by
    intro a; change reindex i (rest f) f some _ (base i (rest f) (f none a)) = _
    rw [reindex_base]; exact rel _ _ _ _)

@[simp] theorem serial_old (z : Before i f) :
    serialTo i f (left i (last i f) z) = reindex i (rest f) f some (fun _ => rfl) z :=
  glue_l _ _ _ _

@[simp] theorem serial_new (b : B) :
    serialTo i f (right i (last i f) b) = cell i f none b := glue_r _ _ _ _

def sheets : Option J → C(B, After i f)
  | none => right i (last i f)
  | some j => (left i (last i f)).comp (cell i (rest f) j)

def toSerial : C(Total i f, After i f) :=
  desc i f ((left i (last i f)).comp (base i (rest f))) (sheets i f) (by
    rintro (_ | j) a
    · exact seam i (last i f) a
    · exact congrArg (left i (last i f)) (rel i (rest f) j a))

@[simp] theorem toSerial_base (x : X) :
    toSerial i f (base i f x) = left i (last i f) (base i (rest f) x) := desc_base _ _ _ _ _ _

@[simp] theorem toSerial_none (b : B) :
    toSerial i f (cell i f none b) = right i (last i f) b := desc_cell _ _ _ _ _ _ _

@[simp] theorem toSerial_some (j : J) (b : B) :
    toSerial i f (cell i f (some j) b) = left i (last i f) (cell i (rest f) j b) :=
  desc_cell _ _ _ _ _ _ _

/-- Homeomorphism identifying simultaneous attachment of an `Option J`-indexed family
with attaching the `J`-indexed family first and then the remaining cell. -/
def serialHomeo : After i f ≃ₜ Total i f := by
  let u := serialTo i f
  let v := toSerial i f
  refine ⟨⟨u, v, ?_, ?_⟩, u.continuous, v.continuous⟩
  · have h : v.comp u = ContinuousMap.id _ := by
      apply glue_ext
      · intro z
        have he : (v.comp u).comp (left i (last i f)) = left i (last i f) := by
          apply ext_total i (rest f)
          · intro x; simp [u, v]
          · intro j b; simp [u, v]
        exact DFunLike.congr_fun he z
      · intro b; simp [u, v]
    exact fun x => DFunLike.congr_fun h x
  · have h : u.comp v = ContinuousMap.id _ := by
      apply ext_total i f
      · intro x; simp [u, v]
      · rintro (_ | j) b <;> simp [u, v]
    exact fun x => DFunLike.congr_fun h x

theorem serialHomeo_old (x : X) :
    serialHomeo i f (left i (last i f) (base i (rest f) x)) = base i f x := by
  change serialTo _ _ _ = _; simp

theorem serialHomeo_sheet (j : J) (b : B) :
    serialHomeo i f (left i (last i f) (cell i (rest f) j b)) = cell i f (some j) b := by
  change serialTo _ _ _ = _; simp

theorem serialHomeo_new (b : B) :
    serialHomeo i f (right i (last i f) b) = cell i f none b := serial_new _ _ _

end Serial

section Batch

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
variable (i : C(A, B)) (D : TopCat.{u} → Prop)

theorem finite_batch (iso : ∀ {U V : TopCat.{u}}, (U ≃ₜ V) → D U → D V)
    (one : ∀ {U : TopCat.{u}} (g : C(A, U)), D U → D (PO i g))
    {X : TopCat.{u}} (hx : D X) (J : Type u) [Finite J] (f : J → C(A, X)) :
    D (Total i f) := by
  let P (K : Type u) : Prop := ∀ (g : K → C(A, X)), D (Total i g)
  apply Finite.induction_empty_option (P := P) (α := J) (h_empty := ?_) (h_option := ?_)
    (of_equiv := ?_) f
  · intro S T e ih g
    exact iso (reindexHomeo i (fun j => g (e j)) g e (fun _ => rfl)) (ih (fun j => g (e j)))
  · intro g
    exact iso (emptyHomeo i g).symm hx
  · intro T _ ih g
    exact iso (serialHomeo i g) (one (last i g) (ih (rest g)))

theorem pushout_batch (iso : ∀ {U V : TopCat.{u}}, (U ≃ₜ V) → D U → D V)
    (one : ∀ {U : TopCat.{u}} (g : C(A, U)), D U → D (PO i g))
    {X Z : TopCat.{u}} (hx : D X) {J : Type u} [Finite J] (f : J → C(A, X))
    (b : X ⟶ Z) (s : TopCat.of (Σ _ : J, B) ⟶ Z)
    (sq : IsPushout (TopCat.ofHom (sigInc (J := J) i)) (TopCat.ofHom (sigMap f)) s b) :
    D Z :=
  iso (TopCat.homeoOfIso sq.flip.isoPushout).symm (finite_batch i D iso one hx J f)

end Batch

end FiniteFamily

section ModelInduction

open FiniteFamily

/-- A topological space admits a finite poset simplicial model if it is homotopy equivalent
to the geometric realization of the nerve of some finite partial order. -/
def Model (X : TopCat.{u}) : Prop :=
  ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P),
    ∃ p : C(G (nerve P), X), HE p

theorem model_transfer {X Y : TopCat.{u}} (e : X ≃ₜ Y) : Model X → Model Y := by
  rintro ⟨P, o, t, p, h⟩
  exact ⟨P, o, t, (e : C(X, Y)).comp p, he_comp h (he_homeo e)⟩

theorem model_initial (X : TopCat.{u}) [IsEmpty X] : Model X := by
  let P := PEmpty.{u + 1}
  let _ : PartialOrder P := inferInstanceAs (PartialOrder PEmpty)
  let _ := ConePair.zeroNerveBoundary (P := P)
  let e : G (nerve P) ≃ₜ X :=
    { toFun := isEmptyElim, invFun := isEmptyElim,
      left_inv := isEmptyElim, right_inv := isEmptyElim,
      continuous_toFun := continuous_of_discreteTopology,
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨P, inferInstance, inferInstance, e, he_homeo e⟩

theorem model_positive {E V : Type u} [Fintype E] [Fintype V] [DecidableEq V]
    {K : Set (Finset V)} [Nonempty (ConePair.Sphere E)]
    (a : Realize K ≃ₜ ConePair.Sphere E) (hep : HEP (sphInc (E := E)))
    {X : TopCat.{u}} (g : C(ConePair.Sphere E, X)) : Model X → Model (PO sphInc g) := by
  classical
  rintro ⟨P, o, t, p, hp⟩
  let _ := o
  let _ := t
  let _ : Fintype P := Fintype.ofFinite _
  let e := chainNerve P
  let b : C(Realize (chains P), G (nerve P)) := (e : C(_, _))
  have hh : HE (p.comp b) := he_comp (f := b) (g := p) (he_homeo e) hp
  obtain ⟨n, m, _, k, h, _⟩ :=
    attach_continuous (K := K) (L := chains P) (Y := X) a (p.comp b) hh g hep
  exact ⟨Obj m, inferInstance, inferInstance, k, h⟩

theorem model_zero {E : Type u} [Fintype E] [IsEmpty E]
    {X : TopCat.{u}} (g : C(ConePair.Sphere E, X)) : Model X → Model (PO sphInc g) := by
  classical
  rintro ⟨P, o, t, p, hp⟩
  let _ := o
  let _ := t
  let _ : Fintype P := Fintype.ofFinite _
  let m : PEmpty.{u + 1} →o P := ⟨isEmptyElim, fun {x} => isEmptyElim x⟩
  obtain ⟨_, k, h, _⟩ := zero_cell m p hp g
  exact ⟨Obj m, inferInstance, inferInstance, k, h⟩

theorem transport_pair {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {E : Type u} [Fintype E] (i : C(A, B))
    (ea : A ≃ₜ ConePair.Sphere E) (eb : B ≃ₜ ConePair.Disk E)
    (h : ∀ a, eb (i a) = sphInc (ea a)) {X : TopCat.{u}} (g : C(A, X)) :
    Model (PO sphInc (g.comp (ea.symm : C(ConePair.Sphere E, A)))) → Model (PO i g) := by
  have hq := IsPushout.of_hasPushout (TopCat.ofHom g) (TopCat.ofHom i)
  have hq' := reframed (A' := TopCat.of (ConePair.Sphere E)) (B' := TopCat.of (ConePair.Disk E))
    hq ea eb sphInc h
  exact model_transfer (TopCat.homeoOfIso hq'.isoPushout).symm

/-- A finite simultaneous cell attachment stage from `X` to `Z`. -/
structure Stage (X Z : TopCat.{u}) where
  I : Type u
  finiteI : Finite I
  Boundary : TopCat.{u}
  Ball : TopCat.{u}
  inclusion : C(Boundary, Ball)
  attach : I → C(Boundary, X)
  oldIn : X ⟶ Z
  sheetsIn : TopCat.of (Σ _ : I, Ball) ⟶ Z
  square : IsPushout (TopCat.ofHom (sigInc (J := I) inclusion))
    (TopCat.ofHom (sigMap attach)) sheetsIn oldIn

/-- Geometric marking identifying the attaching pair of a stage with an `l_∞` sphere/disk pair
having HEP and a finite simplicial sphere triangulation (or empty coordinates in dimension `0`). -/
structure Mark {X Z : TopCat.{u}} (S : Stage X Z) where
  Coordinates : Type u
  coordinatesFintype : Fintype Coordinates
  sphere : S.Boundary ≃ₜ ConePair.Sphere Coordinates
  ball : S.Ball ≃ₜ ConePair.Disk Coordinates
  pair : ∀ a, ball (S.inclusion a) = @sphInc Coordinates coordinatesFintype (sphere a)
  extensionProperty : HEP (@sphInc Coordinates coordinatesFintype)
  source : IsEmpty Coordinates ∨ (Nonempty (ConePair.Sphere Coordinates) ∧
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (K : Set (Finset V)),
      Nonempty (Realize K ≃ₜ ConePair.Sphere Coordinates))

theorem model_stage {X Z : TopCat.{u}} (S : Stage X Z) (M : Mark S) (hx : Model X) : Model Z := by
  let _ := S.finiteI
  let _ := M.coordinatesFintype
  apply pushout_batch S.inclusion Model (@model_transfer)
    (hx := hx) (f := S.attach) (b := S.oldIn) (s := S.sheetsIn) (sq := S.square)
  intro U g hU
  apply transport_pair _ M.sphere M.ball M.pair g
  rcases M.source with ht | ⟨hs, V, t, d, K, ⟨a⟩⟩
  · let _ := ht
    exact model_zero _ hU
  · let _ := hs
    let _ := t
    let _ := d
    exact model_positive a M.extensionProperty _ hU

/-- Finite sequential presentation induction: starting from an empty space and passing through
finitely many marked cell-attachment stages yields a finite poset simplicial model. -/
theorem model_presentation (n : ℕ) (X : ℕ → TopCat.{u}) [IsEmpty (X 0)]
    (s : ∀ k < n, Stage (X k) (X (k + 1))) (m : ∀ k (h : k < n), Mark (s k h)) :
    Model (X n) := by
  induction n with
  | zero => exact model_initial _
  | succ n ih =>
    exact model_stage (s n (Nat.lt_succ_self _)) (m n (Nat.lt_succ_self _))
      (ih (fun k hk => s k (Nat.lt_trans hk (Nat.lt_succ_self _)))
        (fun k hk => m k (Nat.lt_trans hk (Nat.lt_succ_self _))))

/-- Extract a finite simplicial set and a continuous homotopy equivalence from a `Model`. -/
theorem finite_simplicialModel_of_model {X : TopCat.{u}} (h : Model X) :
    ∃ K : SSet.{u}, K.Finite ∧ Nonempty (ContinuousMap.HomotopyEquiv (toTop.obj K) X) := by
  obtain ⟨P, o, t, p, hp⟩ := h
  let _ := o
  let _ := t
  obtain ⟨e, _⟩ := (he_iff_nonempty_homotopyEquiv p).mp hp
  exact ⟨nerve P, nerveFin, ⟨e⟩⟩

end ModelInduction

section EndpointHelpers

theorem all_above {X : Type u} {J : ℕ → Type u}
    (cell : (k : ℕ) → J k → Set X) (sk : ℕ → Set X)
    (cover : ∀ x, ∃ k i, x ∈ cell k i)
    (inc : ∀ k i, cell k i ⊆ sk (k + 1)) (mono : Monotone sk)
    {n : ℕ} (hn : ∀ k ≥ n, IsEmpty (J k)) :
    ∀ N ≥ n, sk N = Set.univ := by
  intro N hN
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨k, i, hx⟩ := cover x
  have hk : k < n := by
    by_contra! h
    exact (hn k h).false i
  exact mono (show k + 1 ≤ N from le_trans (Nat.succ_le_of_lt hk) hN) (inc k i hx)

theorem terminal {X : Type u} {J : ℕ → Type u}
    (cell : (k : ℕ) → J k → Set X) (sk : ℕ → Set X)
    (cover : ∀ x, ∃ k i, x ∈ cell k i)
    (inc : ∀ k i, cell k i ⊆ sk (k + 1)) (mono : Monotone sk)
    (event : ∀ᶠ k in Filter.atTop, IsEmpty (J k)) :
    ∃ n, ∀ N ≥ n, sk N = Set.univ := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 event
  exact ⟨n, all_above cell sk cover inc mono hn⟩

def terminalHomeo {X : Type u} [TopologicalSpace X] {s : Set X} (h : s = Set.univ) : s ≃ₜ X :=
  (Homeomorph.setCongr h).trans (Homeomorph.Set.univ X)

@[simp] theorem terminalHomeo_apply {X : Type u} [TopologicalSpace X]
    {s : Set X} (h : s = Set.univ) (x : s) : terminalHomeo h x = x.val := rfl

abbrev sheet {I : Type u} {A V : TopCat.{u}} (g : TopCat.of (Σ _ : I, A) ⟶ V) (i : I) :
    C(A, V) :=
  g.hom.comp (ContinuousMap.sigmaMk (X := fun _ : I => A) i)

theorem actual_square {I : Type u} {A B V W : TopCat.{u}} (i : C(A, B))
    {l : TopCat.of (Σ _ : I, A) ⟶ TopCat.of (Σ _ : I, B)}
    {g : TopCat.of (Σ _ : I, A) ⟶ V} {d : TopCat.of (Σ _ : I, B) ⟶ W} {old : V ⟶ W}
    (sq : IsPushout l g d old) (marks : ∀ (j : I) (a : A), l ⟨j, a⟩ = ⟨j, i a⟩) :
    IsPushout (TopCat.ofHom (FiniteFamily.sigInc (J := I) i))
      (TopCat.ofHom (FiniteFamily.sigMap (sheet g))) d old := by
  have hl : l = TopCat.ofHom (FiniteFamily.sigInc (J := I) i) := by
    apply ConcreteCategory.hom_ext
    rintro ⟨j, a⟩
    exact marks j a
  have hg : g = TopCat.ofHom (FiniteFamily.sigMap (sheet g)) := by
    ext x; cases x; rfl
  rw [← hl, ← hg]
  exact sq

def restrictChart {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (s : Set A) (s' : Set B) (hs : e '' s = s') : s ≃ₜ s' :=
  (e.image s).trans (Homeomorph.setCongr hs)

theorem pair_square {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {s t : Set A} {s' t' : Set B}
    (hs : e '' s = s') (ht : e '' t = t') (st : s ⊆ t) (st' : s' ⊆ t') (x : s) :
    restrictChart e t t' ht (Set.inclusion st x) =
      Set.inclusion st' (restrictChart e s s' hs x) := by
  apply Subtype.ext
  rfl

theorem pair_square_ulift {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {s t : Set A} {s' t' : Set B}
    (hs : e '' s = s') (ht : e '' t = t') (st : s ⊆ t) (st' : s' ⊆ t') (x : ULift.{u} s) :
    (Homeomorph.ulift.trans (restrictChart e t t' ht)) (ULift.up.{u} (Set.inclusion st x.down)) =
      Set.inclusion st' ((Homeomorph.ulift.trans (restrictChart e s s' hs)) x) :=
  pair_square e hs ht st st' x.down

end EndpointHelpers

end

end FiniteCellAssembly
end HigherToposTheory
