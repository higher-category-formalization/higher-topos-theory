module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Points of the topos of sheaves of sets on a small site

[HTT Remark 6.5.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=684) (April 9, 2017,
printed p. 666) speaks of the points of the topos `X` of sheaves of sets on a small site `(C, J)`.
Such a point `x` is given by its inverse image functor `x^* : X ⥤ Type u`, a left adjoint functor
that preserves finite limits (`SheafToposPoint`). Mathlib works with points of the site: functors
`C ⥤ Type u` with cofiltered category of elements that take covering sieves to jointly surjective
families (`GrothendieckTopology.Point`).

* `SheafToposPoint.toSitePoint` is the point of the site given by `X ↦ x^*(a Hom(-, X))`, where `a`
  is sheafification.
* `SheafToposPoint.sheafFiberIsoInverseImage`: the stalks at this point of the site, which are
  filtered colimits of sections, are the inverse images `x^*`.
* `isConservativeFamilyOfPoints_toSitePoint`: a conservative family of points of the topos gives a
  conservative family of points of the site.
* `sheafToposHasEnoughPoints`: a site with enough points in the sense of Mathlib has a topos with
  enough points.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

variable (J) in
/-- A point of the topos of sheaves of sets on a small site `(C, J)`. It is given by its inverse
image functor `x^*`, a left adjoint functor to sets that preserves finite limits. -/
structure SheafToposPoint where
  /-- The inverse image functor `x^*`. -/
  inverseImage : Sheaf J (Type u) ⥤ Type u
  isLeftAdjoint : inverseImage.IsLeftAdjoint := by infer_instance
  preservesFiniteLimits : PreservesFiniteLimits inverseImage := by infer_instance

namespace SheafToposPoint

attribute [instance] isLeftAdjoint preservesFiniteLimits

variable (x : SheafToposPoint J)

/-- The stalk of a presheaf of sets: the inverse image of its sheafification. -/
@[expose] def presheafStalk : (Cᵒᵖ ⥤ Type u) ⥤ Type u :=
  presheafToSheaf J (Type u) ⋙ x.inverseImage

instance : PreservesFiniteLimits x.presheafStalk :=
  inferInstanceAs (PreservesFiniteLimits (presheafToSheaf J (Type u) ⋙ x.inverseImage))

instance : PreservesColimitsOfSize.{u, u} x.presheafStalk :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u} (presheafToSheaf J (Type u) ⋙ x.inverseImage))

/-- The stalk of `P` is covered by the stalks of the representable presheaves over `P`. -/
theorem exists_presheafStalk_map_eq {P : Cᵒᵖ ⥤ Type u} (t : x.presheafStalk.obj P) :
    ∃ (X : C) (p : yoneda.obj X ⟶ P) (s : x.presheafStalk.obj (yoneda.obj X)),
      x.presheafStalk.map p s = t := by
  obtain ⟨j, s, hs⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves x.presheafStalk (denseAtYoneda P)) t
  exact ⟨j.left, j.hom, s, hs⟩

/-- Elements of the stalks of `P` and `Q` with the same image in the stalk of `R` come from one
element of the stalk of a representable presheaf over `P ×_R Q`. -/
theorem exists_stalk_pullback {P Q R : Cᵒᵖ ⥤ Type u} (f : P ⟶ R) (g : Q ⟶ R)
    (a : x.presheafStalk.obj P) (b : x.presheafStalk.obj Q)
    (h : x.presheafStalk.map f a = x.presheafStalk.map g b) :
    ∃ (X : C) (p : yoneda.obj X ⟶ P) (q : yoneda.obj X ⟶ Q)
      (s : x.presheafStalk.obj (yoneda.obj X)), p ≫ f = q ≫ g ∧
        x.presheafStalk.map p s = a ∧ x.presheafStalk.map q s = b := by
  have sq := (IsPullback.of_hasPullback f g).map x.presheafStalk
  obtain ⟨t, ht₁, ht₂⟩ := Types.exists_of_isPullback sq a b h
  obtain ⟨X, p, s, rfl⟩ := x.exists_presheafStalk_map_eq t
  refine ⟨X, p ≫ pullback.fst f g, p ≫ pullback.snd f g, s, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · rw [Functor.map_comp]; exact ht₁
  · rw [Functor.map_comp]; exact ht₂

/-- The stalk of the terminal presheaf has exactly one element. -/
theorem existsUnique_presheafStalk_terminal :
    ∃! _ : x.presheafStalk.obj (⊤_ (Cᵒᵖ ⥤ Type u)), True :=
  let h := Types.isTerminalEquivUnique _
    (IsTerminal.isTerminalObj x.presheafStalk _ terminalIsTerminal)
  ⟨h.default, trivial, fun _ _ ↦ h.uniq _⟩

/-- The fiber functor of the corresponding point of the site. -/
@[expose] def siteFiber : C ⥤ Type u := yoneda ⋙ x.presheafStalk

instance : IsCofiltered x.siteFiber.Elements where
  nonempty := by
    obtain ⟨t, -⟩ := x.existsUnique_presheafStalk_terminal
    obtain ⟨X, -, s, -⟩ := x.exists_presheafStalk_map_eq t
    exact ⟨Functor.elementsMk _ X s⟩
  cone_objs a b := by
    obtain ⟨X, p, q, s, -, hp, hq⟩ := x.exists_stalk_pullback
      (terminal.from (yoneda.obj a.1)) (terminal.from (yoneda.obj b.1)) a.2 b.2
      (x.existsUnique_presheafStalk_terminal.unique trivial trivial)
    obtain ⟨p, rfl⟩ := yoneda.map_surjective p
    obtain ⟨q, rfl⟩ := yoneda.map_surjective q
    exact ⟨Functor.elementsMk _ X s, ⟨p, hp⟩, ⟨q, hq⟩, trivial⟩
  cone_maps a b f g := by
    obtain ⟨t, ht, -⟩ := Types.unique_of_type_equalizer _ _
      (isLimitForkMapOfIsLimit x.presheafStalk _
        (equalizerIsEqualizer (yoneda.map f.1) (yoneda.map g.1))) a.2 (f.2.trans g.2.symm)
    obtain ⟨X, p, s, rfl⟩ := x.exists_presheafStalk_map_eq t
    obtain ⟨q, hq⟩ := yoneda.map_surjective (p ≫ equalizer.ι (yoneda.map f.1) (yoneda.map g.1))
    refine ⟨Functor.elementsMk _ X s, ⟨q, ?_⟩, ?_⟩
    · change x.presheafStalk.map (yoneda.map q) s = a.2
      rw [hq, Functor.map_comp]
      exact ht
    · apply Functor.Elements.hom_ext
      apply yoneda.map_injective
      change yoneda.map (q ≫ f.1) = yoneda.map (q ≫ g.1)
      rw [Functor.map_comp, Functor.map_comp, hq, Category.assoc, Category.assoc,
        equalizer.condition]

/-- Covering sieves become isomorphisms on stalks. -/
theorem isIso_presheafStalk_map_functorInclusion {X : C} {R : Sieve X} (hR : R ∈ J X) :
    IsIso (x.presheafStalk.map R.functorInclusion) := by
  have hW : J.W R.functorInclusion := fun Z hZ ↦ by
    rw [isSheaf_iff_isSheaf_of_type] at hZ
    exact (Function.bijective_iff_existsUnique _).2
      (Presieve.isSheafFor_iff_yonedaSheafCondition.1 (hZ R hR))
  have := (J.W_iff _).1 hW
  exact inferInstanceAs (IsIso (x.inverseImage.map ((presheafToSheaf J (Type u)).map _)))

/-- The point of the site `(C, J)` with fibers `X ↦ x^*(a(Hom(-, X)))`. -/
@[expose] def toSitePoint : GrothendieckTopology.Point.{u} J where
  fiber := x.siteFiber
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} R hR s := by
    have := x.isIso_presheafStalk_map_functorInclusion hR
    obtain ⟨Y, p, t, ht⟩ := x.exists_presheafStalk_map_eq
      (inv (x.presheafStalk.map R.functorInclusion) s)
    obtain ⟨f, hf⟩ := yoneda.map_surjective (p ≫ R.functorInclusion)
    refine ⟨Y, f, ?_, t, ?_⟩
    · have h := congrArg yonedaEquiv hf
      have : f = (yonedaEquiv p).1 := by simpa [yonedaEquiv] using h
      rw [this]
      exact (yonedaEquiv p).2
    · change x.presheafStalk.map (yoneda.map f) t = s
      rw [hf, Functor.map_comp]
      change x.presheafStalk.map R.functorInclusion (x.presheafStalk.map p t) = s
      rw [ht]
      exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (x.presheafStalk.map R.functorInclusion)) s

/-- The germ map `P(X) → x^*(aP)` at `s ∈ x^*(a(Hom(-, X)))`. -/
@[expose] def germ (P : Cᵒᵖ ⥤ Type u) (X : C) (s : x.toSitePoint.fiber.obj X) :
    P.obj (op X) ⟶ x.presheafStalk.obj P :=
  TypeCat.ofHom fun p ↦ x.presheafStalk.map (yonedaEquiv.symm p) s

/-- Germs are compatible with maps of presheaves. -/
theorem germ_naturality {P Q : Cᵒᵖ ⥤ Type u} (f : P ⟶ Q) (X : C) (s : x.toSitePoint.fiber.obj X) :
    x.germ P X s ≫ x.presheafStalk.map f = f.app (op X) ≫ x.germ Q X s := by
  ext p
  change x.presheafStalk.map f (x.presheafStalk.map (yonedaEquiv.symm p) s) =
    x.presheafStalk.map (yonedaEquiv.symm (f.app (op X) p)) s
  rw [← yonedaEquiv_symm_naturality_right, Functor.map_comp]
  rfl

/-- Germs are compatible with restriction. -/
theorem map_germ (P : Cᵒᵖ ⥤ Type u) {X Y : C} (f : X ⟶ Y) (s : x.toSitePoint.fiber.obj X) :
    P.map f.op ≫ x.germ P X s = x.germ P Y (x.toSitePoint.fiber.map f s) := by
  ext p
  change x.presheafStalk.map (yonedaEquiv.symm (P.map f.op p)) s =
    x.presheafStalk.map (yonedaEquiv.symm p) (x.presheafStalk.map (yoneda.map f) s)
  rw [← yonedaEquiv_symm_naturality_left, Functor.map_comp]
  rfl

/-- The comparison from the stalk at the point of the site to the stalk at `x`. -/
@[expose] def fiberToStalk :
    x.toSitePoint.presheafFiber (A := Type u) ⟶ x.presheafStalk where
  app P := x.toSitePoint.presheafFiberDesc (x.germ P) (fun _ _ f s ↦ x.map_germ P f s)
  naturality P Q f := by
    apply GrothendieckTopology.Point.presheafFiber_hom_ext
    intro X s
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
    refine (congrArg _ (x.toSitePoint.toPresheafFiber_presheafFiberDesc _ _ X s)).trans
      ((x.germ_naturality f X s).symm.trans ?_)
    rw [← Category.assoc]
    exact congrArg (· ≫ _)
      (x.toSitePoint.toPresheafFiber_presheafFiberDesc (x.germ P) _ X s).symm

/-- The comparison `fiberToStalk` takes germs to germs. -/
@[reassoc]
theorem toPresheafFiber_fiberToStalk (P : Cᵒᵖ ⥤ Type u) (X : C) (s : x.toSitePoint.fiber.obj X) :
    x.toSitePoint.toPresheafFiber X s P ≫ x.fiberToStalk.app P = x.germ P X s :=
  x.toSitePoint.toPresheafFiber_presheafFiberDesc (x.germ P) (fun _ _ f s ↦ x.map_germ P f s) X s

/-- The comparison from the stalk at the point of the site to the stalk at `x` is bijective. -/
instance isIso_fiberToStalk_app (P : Cᵒᵖ ⥤ Type u) : IsIso (x.fiberToStalk.app P) := by
  rw [isIso_iff_bijective]
  have hg (X : C) (s : x.toSitePoint.fiber.obj X) (p : P.obj (op X)) :
      x.fiberToStalk.app P (x.toSitePoint.toPresheafFiber X s P p) =
        x.presheafStalk.map (yonedaEquiv.symm p) s :=
    ConcreteCategory.congr_hom (x.toPresheafFiber_fiberToStalk P X s) p
  constructor
  · intro a b h
    obtain ⟨X, s, p, rfl⟩ := x.toSitePoint.toPresheafFiber_jointly_surjective (A := Type u) a
    obtain ⟨Y, t, q, rfl⟩ := x.toSitePoint.toPresheafFiber_jointly_surjective (A := Type u) b
    rw [hg, hg] at h
    obtain ⟨Z, f, g, r, hfg, rfl, rfl⟩ := x.exists_stalk_pullback _ _ _ _ h
    obtain ⟨f, rfl⟩ := yoneda.map_surjective f
    obtain ⟨g, rfl⟩ := yoneda.map_surjective g
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at hfg
    have h₁ := x.toSitePoint.toPresheafFiber_w_apply f r P p
    have h₂ := x.toSitePoint.toPresheafFiber_w_apply g r P q
    exact h₁.symm.trans ((congrArg _ (yonedaEquiv.symm.injective hfg)).trans h₂)
  · intro t
    obtain ⟨X, p, s, rfl⟩ := x.exists_presheafStalk_map_eq t
    exact ⟨x.toSitePoint.toPresheafFiber X s P (yonedaEquiv p), (hg X s _).trans (by
      rw [Equiv.symm_apply_apply])⟩

/-- The stalk at `x` is the filtered colimit of sections given by the point of the site. -/
def presheafFiberIsoStalk : x.toSitePoint.presheafFiber (A := Type u) ≅ x.presheafStalk :=
  NatIso.ofComponents (fun P ↦ asIso (x.fiberToStalk.app P))
    (fun f ↦ x.fiberToStalk.naturality f)

/-- On sheaves, the fiber functor of the point of the site is the inverse image functor. -/
def sheafFiberIsoInverseImage : x.toSitePoint.sheafFiber (A := Type u) ≅ x.inverseImage :=
  Functor.isoWhiskerLeft (sheafToPresheaf J (Type u)) x.presheafFiberIsoStalk ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso (sheafificationAdjunction J (Type u)).counit) x.inverseImage ≪≫
        Functor.leftUnitor _

end SheafToposPoint

/-- The point of the topos of sheaves given by a point of the site. -/
@[expose] def sheafToposPointOfSitePoint (Φ : GrothendieckTopology.Point.{u} J) :
    SheafToposPoint J where
  inverseImage := Φ.sheafFiber

variable (J) in
/-- The topos of sheaves of sets on `(C, J)` has enough points: a morphism of sheaves is an
isomorphism if its inverse images at all points of the topos are bijections. -/
@[expose] def SheafToposHasEnoughPoints : Prop :=
  JointlyReflectIsomorphisms fun x : SheafToposPoint J ↦ x.inverseImage

/-- If a family of points of the topos is conservative, then so is the family of the corresponding
points of the site. -/
theorem isConservativeFamilyOfPoints_toSitePoint {ι : Type*} (x : ι → SheafToposPoint J)
    (hx : JointlyReflectIsomorphisms fun i ↦ (x i).inverseImage) :
    (ObjectProperty.ofObj fun i ↦ (x i).toSitePoint).IsConservativeFamilyOfPoints where
  jointlyReflectIsomorphisms_type :=
    { isIso := fun g h ↦ by
        have (i : ι) : IsIso ((x i).inverseImage.map g) :=
          (NatIso.isIso_map_iff (x i).sheafFiberIsoInverseImage g).1
            (h ⟨_, ObjectProperty.ofObj_apply _ i⟩)
        exact hx.isIso g }

/-- If the site has a conservative family of points, then its topos has enough points. -/
theorem SheafToposHasEnoughPoints.of_isConservativeFamilyOfPoints
    {P : ObjectProperty (GrothendieckTopology.Point.{u} J)}
    (hP : P.IsConservativeFamilyOfPoints) : SheafToposHasEnoughPoints J where
  isIso g h := by
    have (Φ : P.FullSubcategory) : IsIso (Φ.obj.sheafFiber.map g) :=
      h (sheafToposPointOfSitePoint Φ.obj)
    exact hP.jointlyReflectIsomorphisms_type.isIso g

/-- A site with enough points in the sense of Mathlib has a topos with enough points. -/
theorem sheafToposHasEnoughPoints [GrothendieckTopology.HasEnoughPoints.{u} J] :
    SheafToposHasEnoughPoints J := by
  obtain ⟨P, -, hP⟩ := GrothendieckTopology.HasEnoughPoints.exists_objectProperty.{u} J
  exact .of_isConservativeFamilyOfPoints hP

end

end HigherToposTheory.LocalModelStructure
