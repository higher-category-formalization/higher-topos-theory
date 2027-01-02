module

public import Mathlib.CategoryTheory.RestrictedYoneda
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Compactness.Compact

/-! # Finite invariant generators of continuous discrete actions

For the ordinary continuous-discrete G-set topos in [HTT Remark 7.1.6.14, IAS April
2017 p.716](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734), arbitrary objects
are actual filtered colimits of finite invariant subactions. The arrows and colimits live
in the full subcategory of continuous actions. The resulting restricted Yoneda on genuine
finite continuous G-sets is fully faithful: compatible maps on finite probes reconstruct
the original equivariant map. This is not yet an essential image or ∞-topos theorem. -/

@[expose] public section
open CategoryTheory Limits Set
universe u
namespace HigherToposTheory.FiniteInvariantStages
variable {G : Type u} [Group G] [TopologicalSpace G]

abbrev Carrier (A : SingleObj G ⥤ Type u) := A.obj (SingleObj.star G)
abbrev act (A : SingleObj G ⥤ Type u) (g : G) (x : Carrier A) := A.map (X := SingleObj.star G) (Y := SingleObj.star G) g x

def discreteContinuous (G : Type u) [Group G] [TopologicalSpace G] : ObjectProperty (SingleObj G ⥤ Type u) :=
  fun A => ∀ x : Carrier A, @Continuous G (Carrier A) _ ⊥ (fun g => act A g x)

abbrev Stage (A : SingleObj G ⥤ Type u) := {s : Set (Carrier A) // s.Finite ∧ ∀ g x, x ∈ s → act A g x ∈ s}

variable (A : SingleObj G ⥤ Type u)

instance : Nonempty (Stage A) := ⟨⟨∅,finite_empty,fun _ _ h => h.elim⟩⟩
def join (s t : Stage A) : Stage A :=
  ⟨s.val ∪ t.val,s.2.1.union t.2.1,fun g x h => h.elim
    (fun hx => Or.inl (s.2.2 g x hx)) (fun hx => Or.inr (t.2.2 g x hx))⟩
instance : IsDirectedOrder (Stage A) :=
  ⟨fun s t => ⟨join A s t,fun _ hx => Or.inl hx,fun _ hx => Or.inr hx⟩⟩

/-- Finite invariant saturation. We take the union of the actual orbits of the given points;
the acting group need not itself be finite, and the finite subset need not be invariant. -/
def hull (hA : discreteContinuous G A) [CompactSpace G] (s : Set (Carrier A)) (hs : s.Finite) : Stage A := by
  let : TopologicalSpace (Carrier A) := ⊥
  let : DiscreteTopology (Carrier A) := ⟨rfl⟩
  let orbit (x : Carrier A) := Set.range (fun g : G => act A g x)
  refine ⟨⋃ x ∈ s, orbit x,hs.biUnion (fun x _ => (isCompact_range (hA x)).finite_of_discrete),?_⟩
  intro g y hy
  obtain ⟨x,hxs,h,hxy⟩ := mem_iUnion₂.mp hy
  refine mem_iUnion₂.mpr ⟨x,hxs,g*h,?_⟩
  subst y
  exact ConcreteCategory.congr_hom (A.map_comp (X := SingleObj.star G) (Y := SingleObj.star G)
    (Z := SingleObj.star G) h g) x

theorem subset_hull (hA : discreteContinuous G A) [CompactSpace G] (s : Set (Carrier A)) (hs : s.Finite) :
    s ⊆ (hull A hA s hs).val := by
  intro x hx
  exact mem_iUnion₂.mpr ⟨x,hx,(1:G),ConcreteCategory.congr_hom (A.map_id (SingleObj.star G)) x⟩

def restriction (s : Stage A) : SingleObj G ⥤ Type u where
  obj _ := s.val
  map g := ↾fun x => ⟨act A g x.1,s.2.2 g _ x.2⟩
  map_id _ := by ext x; exact ConcreteCategory.congr_hom (A.map_id (SingleObj.star G)) x.val
  map_comp g h := by
    ext x
    exact ConcreteCategory.congr_hom (A.map_comp (X := SingleObj.star G) (Y := SingleObj.star G)
      (Z := SingleObj.star G) g h) x.val

theorem continuous_restriction (s : Stage A) (hA : discreteContinuous G A) : discreteContinuous G (restriction A s) := by
  intro x
  change s.val at x
  let : TopologicalSpace (Carrier A) := ⊥
  let : DiscreteTopology (Carrier A) := ⟨rfl⟩
  have h : Continuous (fun g : G => (⟨act A g x.val, s.2.2 g _ x.2⟩ : s.val)) :=
    (hA x.val).subtype_mk (fun g => s.2.2 g _ x.2)
  change @Continuous G s.val _ ⊥ (fun g : G => ⟨act A g x.val, s.2.2 g _ x.2⟩)
  exact Eq.mp (congrArg (fun t : TopologicalSpace s.val =>
    @Continuous G s.val _ t (fun g : G => ⟨act A g x.val, s.2.2 g _ x.2⟩))
    (inferInstance : DiscreteTopology s.val).eq_bot) h

def inclusion {s t : Stage A} (h : s ≤ t) : restriction A s ⟶ restriction A t :=
  SingleObj.natTrans (↾fun x => ⟨x.val,h x.2⟩) (by intros; rfl)

def stages : Stage A ⥤ SingleObj G ⥤ Type u where
  obj s := restriction A s
  map f := inclusion A (leOfHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

def stageIn (s : Stage A) : restriction A s ⟶ A :=
  SingleObj.natTrans (↾fun x => x.val) (by intros; rfl)

def cocone : Cocone (stages A) where
  pt := A
  ι := {app := stageIn A, naturality := by intros; rfl}

noncomputable def isColimit_stages [CompactSpace G] (hA : discreteContinuous G A) : IsColimit (cocone A) := by
  apply evaluationJointlyReflectsColimits
  intro k
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    let s := hull A hA {x} (finite_singleton x)
    exact ⟨s,⟨x,subset_hull A hA {x} (finite_singleton x) (mem_singleton x)⟩,rfl⟩
  · intro s x y h
    exact ⟨s,𝟙 s,Subtype.ext h⟩

section Internal
variable (X : (discreteContinuous G).FullSubcategory)

abbrev continuousStages := (discreteContinuous G).lift (stages X.obj)
  (fun s => continuous_restriction X.obj s X.property)

def continuousCocone : Cocone (continuousStages X) where
  pt := X
  ι := {app := fun s => ObjectProperty.homMk (stageIn X.obj s), naturality := by intros; rfl}

noncomputable def isColimit_continuous [CompactSpace G] : IsColimit (continuousCocone X) :=
  isColimitOfReflects (discreteContinuous G).ι (isColimit_stages X.obj X.property)

/-- A single finite stage contains the image of any map *from* a finite action
into X, by taking the saturation of the image of the underlying equivariant map. -/
theorem finite_map_factors [CompactSpace G] (Y : (discreteContinuous G).FullSubcategory)
    [Finite (Carrier Y.obj)] (f : Y ⟶ X) :
    ∃ (s : Stage X.obj) (g : Y ⟶ (continuousStages X).obj s), g ≫ (continuousCocone X).ι.app s = f := by
  let φ := fun y : Carrier Y.obj => f.hom.app (SingleObj.star G) y
  let s := hull X.obj X.property (Set.range φ) (Set.finite_range φ)
  have hm (y : Carrier Y.obj) : φ y ∈ s.val :=
    subset_hull X.obj X.property _ (Set.finite_range φ) (Set.mem_range_self y)
  let g : Y.obj ⟶ restriction X.obj s := SingleObj.natTrans (↾fun y => ⟨φ y,hm y⟩) (by
    intro h
    ext y
    apply Subtype.ext
    exact f.hom.naturality_apply (X := SingleObj.star G) (Y := SingleObj.star G) h y)
  exact ⟨s,ObjectProperty.homMk g,rfl⟩

/-- The finite-generator presentation detects noncompact actions: it suffices
that Hom(X,–) preserves just this specific filtered colimit, not all colimits. -/
theorem finite_of_preserves_own_presentation [CompactSpace G]
    [PreservesColimit (continuousStages X) (coyoneda.obj (Opposite.op X))] :
    Finite (Carrier X.obj) := by
  have hc := isColimitOfPreserves (coyoneda.obj (Opposite.op X)) (isColimit_continuous X)
  obtain ⟨s,f,he⟩ := Types.jointly_surjective_of_isColimit hc (𝟙 X)
  change f ≫ (continuousCocone X).ι.app s = 𝟙 X at he
  let := s.2.1.to_subtype
  refine Finite.of_surjective (fun z : s.val => z.val) (fun x => ?_)
  refine ⟨f.hom.app (SingleObj.star G) x,?_⟩
  exact congrArg (fun t : X ⟶ X => t.hom.app (SingleObj.star G) x) he

end Internal

section Density
variable (G) in
def isFiniteAction : ObjectProperty (discreteContinuous G).FullSubcategory := fun X => Finite (Carrier X.obj)

def asFiniteStage (X : (discreteContinuous G).FullSubcategory) (s : Stage X.obj) :
    (isFiniteAction G).FullSubcategory :=
  ⟨(continuousStages X).obj s, s.2.1.to_subtype⟩

abbrev probes (G : Type u) [Group G] [TopologicalSpace G] :=
  Presheaf.restrictedYoneda (isFiniteAction G).ι

variable {X Y : (discreteContinuous G).FullSubcategory}
def extractedCocone (α : (probes G).obj X ⟶ (probes G).obj Y) : Cocone (continuousStages X) where
  pt := Y
  ι := {
    app s := α.app (Opposite.op (asFiniteStage X s)) ((continuousCocone X).ι.app s)
    naturality := by
      intro s t f
      let u : asFiniteStage X s ⟶ asFiniteStage X t := ObjectProperty.homMk ((continuousStages X).map f)
      have e := α.naturality_apply u.op ((continuousCocone X).ι.app t)
      exact e.symm }

noncomputable abbrev recover [CompactSpace G] (α : (probes G).obj X ⟶ (probes G).obj Y) : X ⟶ Y :=
  (isColimit_continuous X).desc (extractedCocone α)

theorem probe_recover [CompactSpace G] (α : (probes G).obj X ⟶ (probes G).obj Y) :
    (probes G).map (recover α) = α := by
  apply NatTrans.ext
  funext T
  ext f
  let Z := T.unop
  let : Finite (Carrier Z.obj.obj) := Z.property
  obtain ⟨s,g,hg⟩ := finite_map_factors X Z.obj f
  let u : Z ⟶ asFiniteStage X s := ObjectProperty.homMk g
  have e := α.naturality_apply u.op ((continuousCocone X).ι.app s)
  have fac := (isColimit_continuous X).fac (extractedCocone α) s
  change f ≫ recover α = α.app T f
  rw [← hg]
  exact (Category.assoc g _ _).trans ((congrArg (fun h => g ≫ h) fac).trans e.symm)

/-- The actual restricted Yoneda functor is fully faithful. A transformation on
*all finite continuous probes and their maps* uniquely reconstructs an equivariant
map of arbitrary continuous discrete actions. No sheaf criterion is assumed. -/
noncomputable def fullyFaithful_probes [CompactSpace G] : (probes G).FullyFaithful where
  preimage := recover
  map_preimage := probe_recover
  preimage_map {X Y} f := by
    apply (isColimit_continuous X).hom_ext
    intro s
    exact (isColimit_continuous X).fac (extractedCocone ((probes G).map f)) s

end Density

end HigherToposTheory.FiniteInvariantStages
