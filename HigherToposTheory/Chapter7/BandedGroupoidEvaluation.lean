module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Evaluation on identity-band maps from `BA` to an `A`-banded groupoid

This file proves the ordinary groupoid functor theorem (`SingleObj A ⥤ G`) forming the groupoid
model of the degree-one `Spaces` case of
[HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750)
(April 9, 2017, printed p. 732) for an abelian group `A` and an arbitrary (not necessarily
skeletal) groupoid `G` equipped with a coherent `A`-band. The identification of `1`-gerbes with
connected groupoids, of `K(A, 1)` with `nerve (SingleObj A)`, and of the mapping spaces and the
summand in the Lemma with the nerves used here is not formalized.

The general `∞`-topos, arbitrary-degree statement of HTT Lemma 7.2.2.24 is not formalized here and
remains `planned` in `docs/ledger.csv`.

## Mathematical overview

Let `A` be a commutative group and `G` a groupoid equipped with a coherent `A`-band `b : Band A G`:
multiplicative isomorphisms `b.atObj y : A ≃* End y` (every endomorphism in a groupoid is
invertible, so `End y` is the automorphism group of `y`) satisfying the conjugation-invariance law
`((b.atObj y) a).asHom ≫ f = f ≫ ((b.atObj z) a).asHom` for all morphisms `f : y ⟶ z` in `G`.

Every functor `F : SingleObj A ⥤ G` induces an endomorphism `degree b F : A →* A` via
`a ↦ (b.atObj (F.obj ★))⁻¹ (F.map a)`. Naturality along any natural transformation `η : F ⟶ H`,
combined with `b.transport` and cancellation of the invertible component `η.app ★`, forces
`degree b F = degree b H`. Thus there are no natural transformations between functors of different
degrees, and the entire functor groupoid decomposes as an equivalence
`allDegreesEquiv b : (SingleObj A ⥤ G) ≌ Discrete (A →* A) × G`
intertwining evaluation at `SingleObj.star A` with projection onto `G`.

On the actual full subcategory `(hasDegree b θ).FullSubcategory` of functors of a fixed degree
`θ : A →* A` (in particular, the identity-band full subgroupoid `hasIdentityBand b` for
`θ = MonoidHom.id A`), evaluation at `SingleObj.star A` has an explicit inverse functor
`lift b θ : G ⥤ (hasDegree b θ).FullSubcategory` with both composites literally identity functors
(`eval_lift` and `lift_eval`). On a common universe, the induced map of nerves is an actual
isomorphism `nerveIso β θ : nerve ((hasDegree β θ).FullSubcategory) ≅ nerve G'`. Over a specified
target object `y : G`, the comma category `CostructuredArrow (eval b θ) y` (which models the
homotopy fiber because `G` is a groupoid) has the explicit terminal object `basedPoint b θ y`
(`basedTerminal b θ y`), while the unrestricted comma fiber over `y` is equivalent to the discrete
category `Discrete (A →* A)` (`unrestrictedFiberEquiv b y`).

## Main declarations

* `Band`: a coherent `A`-band on a groupoid `G`.
* `degree`, `map_eq_band`, `degree_eq`: the induced endomorphism `A →* A` of a functor
  `SingleObj A ⥤ G` and its invariance under natural transformations.
* `hasDegree`, `hasIdentityBand`: full-subcategory predicates for fixed degree `θ` and for the
  identity band `MonoidHom.id A`.
* `sectionAt`, `degree_section`, `evalAll`, `eval`, `lift`, `evalId`, `liftId`: evaluation and
  its explicit section functor.
* `evalFF`, `evalEquiv`, `evalIdEquiv`, `recover`, `eval_lift`, `lift_eval`, `evalId_liftId`,
  `liftId_evalId`: strict isomorphism of categories and equivalence between each degree
  subgroupoid (in particular the identity-band subgroupoid) and `G`.
* `nerveIso`, `nerveIsoId`: induced isomorphism of nerves on a common universe.
* `encode`, `decode`, `encodeFF`, `allDegreesEquiv`: classification of the entire functor
  groupoid `SingleObj A ⥤ G` as `Discrete (A →* A) × G`.
* `basedPoint`, `basedTerminal`, `basedPointId`, `basedTerminalId`: contractibility (terminal
  object) of the degree-`θ` comma fiber over `y : G`.
* `unrestrictedFiberDegree`, `unrestrictedFiberSection`, `unrestrictedFiberDegreeFF`,
  `unrestrictedFiberEquiv`: equivalence of the unrestricted comma fiber over `y : G` with
  `Discrete (A →* A)`.
-/

@[expose] public section

universe u v w

namespace HigherToposTheory.BandedGroupoidEvaluation

open CategoryTheory

variable {A : Type u} [CommGroup A] {G : Type w} [Groupoid.{v} G]

/-- A coherent trivialization of all automorphism groups of a groupoid `G` by an abelian group `A`.
Since `G` is a groupoid, every endomorphism in `End y` is invertible. -/
structure Band (A : Type u) [CommGroup A] (G : Type w) [Groupoid.{v} G] where
  /-- Identification of `A` with the automorphism group `End y` at each object `y : G`. -/
  atObj : ∀ y : G, A ≃* End y
  /-- Coherence under transport along morphisms of `G` (conjugation invariance). -/
  transport : ∀ {y z : G} (f : y ⟶ z) (a : A),
    ((atObj y) a).asHom ≫ f = f ≫ ((atObj z) a).asHom

variable (b : Band A G)

/-- The endomorphism of `A` induced by a functor `F : SingleObj A ⥤ G` via the band `b`. -/
def degree (F : SingleObj A ⥤ G) : A →* A :=
  (b.atObj (F.obj (SingleObj.star A))).symm.toMonoidHom.comp
    ((F.mapEnd (SingleObj.star A)).comp (SingleObj.toEnd A).toMonoidHom)

/-- Recovering the action of `F : SingleObj A ⥤ G` on morphisms from `degree b F` and the band. -/
theorem map_eq_band (F : SingleObj A ⥤ G) (a : A) :
    ((b.atObj (F.obj (SingleObj.star A))) (degree b F a)).asHom =
      F.map (X := SingleObj.star A) (Y := SingleObj.star A) a := by
  change ((b.atObj _) ((b.atObj _).symm _)).asHom = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Any natural transformation between functors `SingleObj A ⥤ G` preserves the induced degree. -/
theorem degree_eq {F H : SingleObj A ⥤ G} (η : F ⟶ H) : degree b F = degree b H := by
  ext a
  apply (b.atObj (H.obj (SingleObj.star A))).injective
  apply End.ext
  apply (cancel_epi (η.app (SingleObj.star A))).1
  rw [← b.transport _ (degree b F a), map_eq_band, map_eq_band]
  exact η.naturality a

/-- The full-subcategory predicate selecting functors `SingleObj A ⥤ G` of degree `θ`. All natural
transformations between functors of degree `θ` survive in `(hasDegree b θ).FullSubcategory`. -/
def hasDegree (θ : A →* A) : ObjectProperty (SingleObj A ⥤ G) := fun F => degree b F = θ

/-- The full-subcategory predicate selecting identity-band functors `SingleObj A ⥤ G`. -/
abbrev hasIdentityBand : ObjectProperty (SingleObj A ⥤ G) :=
  hasDegree b (MonoidHom.id A)

/-- The canonical functor `SingleObj A ⥤ G` landing at `y : G` with degree `θ`. -/
def sectionAt (θ : A →* A) (y : G) : SingleObj A ⥤ G :=
  SingleObj.functor ((b.atObj y).toMonoidHom.comp θ)

/-- The canonical section `sectionAt b θ y` has degree `θ`. -/
theorem degree_section (θ : A →* A) (y : G) : degree b (sectionAt b θ y) = θ := by
  ext a
  exact (b.atObj y).symm_apply_apply (θ a)

/-- Evaluation of all functors `SingleObj A ⥤ G` at the unique object `SingleObj.star A`. -/
def evalAll : (SingleObj A ⥤ G) ⥤ G where
  obj F := F.obj (SingleObj.star A)
  map f := f.app (SingleObj.star A)

/-- Evaluation at `SingleObj.star A` restricted to the full subgroupoid of degree-`θ` functors. -/
def eval (θ : A →* A) : (hasDegree b θ).FullSubcategory ⥤ G where
  obj F := F.obj.obj (SingleObj.star A)
  map f := f.hom.app (SingleObj.star A)

/-- Evaluation on the identity-band full subgroupoid. -/
abbrev evalId : (hasIdentityBand b).FullSubcategory ⥤ G :=
  eval b (MonoidHom.id A)

/-- The explicit inverse functor sending `y : G` to `sectionAt b θ y` and lifting every morphism
of `G` to a natural transformation via `b.transport`. -/
def lift (θ : A →* A) : G ⥤ (hasDegree b θ).FullSubcategory where
  obj y := ⟨sectionAt b θ y, degree_section b θ y⟩
  map f := ObjectProperty.homMk (SingleObj.natTrans f (fun a => b.transport f (θ a)))
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- The explicit inverse functor for the identity-band full subgroupoid. -/
abbrev liftId : G ⥤ (hasIdentityBand b).FullSubcategory :=
  lift b (MonoidHom.id A)

/-- `eval b θ` is literally the restriction of `evalAll` along the full-subcategory inclusion. -/
theorem iota_comp_evalAll (θ : A →* A) :
    (hasDegree b θ).ι ⋙ evalAll (A := A) (G := G) = eval b θ :=
  rfl

/-- Every arrow of `G` lifts uniquely to a natural transformation between functors of degree `θ`. -/
def evalFF (θ : A →* A) : (eval b θ).FullyFaithful where
  preimage {F H} f := ObjectProperty.homMk (SingleObj.natTrans f (fun a => by
    have hF := map_eq_band b F.obj a
    have hH := map_eq_band b H.obj a
    rw [show degree b F.obj = θ from F.property] at hF
    rw [show degree b H.obj = θ from H.property] at hH
    exact hF ▸ hH ▸ b.transport f (θ a)))
  map_preimage _ := rfl
  preimage_map f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext x
    cases x
    rfl

/-- Evaluation at `SingleObj.star A` is an equivalence from the degree-`θ` full subgroupoid to `G`.
-/
def evalEquiv (θ : A →* A) : (hasDegree b θ).FullSubcategory ≌ G :=
  CategoryTheory.Equivalence.mk (eval b θ) (lift b θ)
    (NatIso.ofComponents
      (fun F => (evalFF b θ).preimageIso (Iso.refl (F.obj.obj (SingleObj.star A))))
      (fun f => (evalFF b θ).map_injective
        ((Category.comp_id (f.hom.app (SingleObj.star A))).trans
          (Category.id_comp (f.hom.app (SingleObj.star A))).symm)))
    (Iso.refl _)

/-- Evaluation at `SingleObj.star A` is an equivalence from the identity-band full subgroupoid to
`G`. -/
abbrev evalIdEquiv : (hasIdentityBand b).FullSubcategory ≌ G :=
  evalEquiv b (MonoidHom.id A)

/-- Lifting the evaluated object strictly recovers any degree-`θ` functor. -/
theorem recover (θ : A →* A) (F : (hasDegree b θ).FullSubcategory) :
    (lift b θ).obj ((eval b θ).obj F) = F := by
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.hext (fun x => by cases x; rfl) ?_
  intro x y f
  cases x
  cases y
  apply heq_of_eq
  have h := map_eq_band b F.obj f
  rwa [show degree b F.obj = θ from F.property] at h

/-- Composing `eval b θ` with `lift b θ` is strictly the identity functor. -/
theorem eval_lift (θ : A →* A) : eval b θ ⋙ lift b θ = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (recover b θ) ?_
  intro F H f
  apply (evalFF b θ).map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  change f.hom.app (SingleObj.star A) = 𝟙 _ ≫ f.hom.app (SingleObj.star A) ≫ 𝟙 _
  simp

/-- Composing `lift b θ` with `eval b θ` is definitionally the identity functor. -/
theorem lift_eval (θ : A →* A) : lift b θ ⋙ eval b θ = 𝟭 _ :=
  rfl

/-- Composing `evalId b` with `liftId b` is strictly the identity functor. -/
theorem evalId_liftId : evalId b ⋙ liftId b = 𝟭 _ :=
  eval_lift b (MonoidHom.id A)

/-- Composing `liftId b` with `evalId b` is definitionally the identity functor. -/
theorem liftId_evalId : liftId b ⋙ evalId b = 𝟭 _ :=
  rfl

/-- On a common universe, evaluation induces an actual isomorphism of nerves in every degree `θ`. -/
def nerveIso {A' G' : Type u} [CommGroup A'] [Groupoid.{u} G']
    (β : Band A' G') (θ : A' →* A') :
    nerve ((hasDegree β θ).FullSubcategory) ≅ nerve G' :=
  nerveFunctor.mapIso
    (show Cat.of ((hasDegree β θ).FullSubcategory) ≅ Cat.of G' from {
      hom := (eval β θ).toCatHom
      inv := (lift β θ).toCatHom
      hom_inv_id := Cat.Hom.ext (eval_lift β θ)
      inv_hom_id := Cat.Hom.ext (lift_eval β θ) })

/-- On a common universe, evaluation on the identity-band full subgroupoid induces an isomorphism
of nerves `nerve ((hasIdentityBand β).FullSubcategory) ≅ nerve G'`. -/
abbrev nerveIsoId {A' G' : Type u} [CommGroup A'] [Groupoid.{u} G'] (β : Band A' G') :
    nerve ((hasIdentityBand β).FullSubcategory) ≅ nerve G' :=
  nerveIso β (MonoidHom.id A')

/-- Encoding the entire functor groupoid `SingleObj A ⥤ G` by `(degree, value at ★)`. -/
def encode : (SingleObj A ⥤ G) ⥤ Discrete (A →* A) × G where
  obj F := (Discrete.mk (degree b F), F.obj (SingleObj.star A))
  map f := (Discrete.eqToHom (degree_eq b f), f.app (SingleObj.star A))
  map_id _ := Prod.hom_ext (Subsingleton.elim _ _) rfl
  map_comp _ _ := Prod.hom_ext (Subsingleton.elim _ _) rfl

/-- Explicit inverse functor decoding `(degree, target object)` to `sectionAt`. -/
def decode : Discrete (A →* A) × G ⥤ (SingleObj A ⥤ G) where
  obj Y := sectionAt b Y.1.as Y.2
  map {Y Z} f := SingleObj.natTrans f.2 (fun a => by
    have h : Y.1.as = Z.1.as := Discrete.eq_of_hom f.1
    change ((b.atObj Y.2) (Y.1.as a)).asHom ≫ f.2 = f.2 ≫ ((b.atObj Z.2) (Z.1.as a)).asHom
    rw [h]
    exact b.transport f.2 (Z.1.as a))
  map_id _ := by
    apply NatTrans.ext
    funext x
    cases x
    rfl
  map_comp _ _ := by
    apply NatTrans.ext
    funext x
    cases x
    rfl

/-- `encode b` is fully faithful: morphisms in `SingleObj A ⥤ G` exist only within a fixed degree,
where they correspond bijectively to morphisms between the evaluated target objects. -/
def encodeFF : (encode b).FullyFaithful where
  preimage {F H} f := SingleObj.natTrans f.2 (fun a => by
    have h : degree b F = degree b H := Discrete.eq_of_hom f.1
    have hF := map_eq_band b F a
    rw [h] at hF
    exact hF ▸ map_eq_band b H a ▸ b.transport f.2 (degree b H a))
  map_preimage _ := Prod.hom_ext (Subsingleton.elim _ _) rfl
  preimage_map _ := by
    apply NatTrans.ext
    funext x
    cases x
    rfl

/-- The full functor groupoid `SingleObj A ⥤ G` is equivalent to `Discrete (A →* A) × G`,
with functor `encode b` and explicit inverse `decode b`. -/
def allDegreesEquiv : (SingleObj A ⥤ G) ≌ Discrete (A →* A) × G :=
  CategoryTheory.Equivalence.mk (encode b) (decode b)
    (NatIso.ofComponents
      (fun F => (encodeFF b).preimageIso
        ((Discrete.eqToIso (degree_section b (degree b F) (F.obj (SingleObj.star A)))).symm.prod
          (Iso.refl (F.obj (SingleObj.star A)))))
      (fun f => (encodeFF b).map_injective (Prod.hom_ext (Subsingleton.elim _ _)
        ((Category.comp_id (f.app (SingleObj.star A))).trans
          (Category.id_comp (f.app (SingleObj.star A))).symm))))
    (NatIso.ofComponents
      (fun Y => (Discrete.eqToIso (degree_section b Y.1.as Y.2)).prod (Iso.refl Y.2))
      (fun f => Prod.hom_ext (Subsingleton.elim _ _)
        ((Category.comp_id f.2).trans (Category.id_comp f.2).symm)))

/-- Projecting `encode b` onto the `G` factor is definitionally `evalAll`. -/
theorem encode_comp_snd :
    encode b ⋙ CategoryTheory.Prod.snd (Discrete (A →* A)) G = evalAll (A := A) (G := G) :=
  rfl

/-- The canonical basepoint in the comma fiber `CostructuredArrow (eval b θ) y` over `y : G`.
Because `G` is a groupoid, all arrows in `G` are invertible, so this comma category models the
homotopy fiber of evaluation at `y`. -/
def basedPoint (θ : A →* A) (y : G) : CostructuredArrow (eval b θ) y :=
  CostructuredArrow.mk (Y := (lift b θ).obj y) (𝟙 y)

/-- The canonical basepoint in the identity-band comma fiber over `y : G`. -/
abbrev basedPointId (y : G) : CostructuredArrow (evalId b) y :=
  basedPoint b (MonoidHom.id A) y

/-- The comma fiber `CostructuredArrow (eval b θ) y` is contractible: `basedPoint b θ y` is a
terminal object. -/
def basedTerminal (θ : A →* A) (y : G) : Limits.IsTerminal (basedPoint b θ y) := by
  refine Limits.IsTerminal.ofUniqueHom (fun Y => CostructuredArrow.homMk
    ((evalFF b θ).preimage (X := Y.left) (Y := (lift b θ).obj y) Y.hom) ?_) ?_
  · change _ ≫ 𝟙 y = _
    exact (congrArg (fun (g : (eval b θ).obj Y.left ⟶ y) => g ≫ 𝟙 y)
      ((evalFF b θ).map_preimage (X := Y.left) (Y := (lift b θ).obj y) Y.hom)).trans
      (Category.comp_id _)
  · intro Y f
    apply CostructuredArrow.hom_ext
    apply (evalFF b θ).map_injective
    have h := CostructuredArrow.w f
    change (eval b θ).map f.left ≫ 𝟙 y = Y.hom at h
    exact ((Category.comp_id ((eval b θ).map f.left)).symm.trans h).trans
      ((evalFF b θ).map_preimage (X := Y.left) (Y := (lift b θ).obj y) Y.hom).symm

/-- The identity-band comma fiber over `y : G` is contractible. -/
abbrev basedTerminalId (y : G) : Limits.IsTerminal (basedPointId b y) :=
  basedTerminal b (MonoidHom.id A) y

/-- Degree extraction on the unrestricted comma fiber `CostructuredArrow evalAll y`. -/
def unrestrictedFiberDegree (y : G) :
    CostructuredArrow (evalAll (A := A) (G := G)) y ⥤ Discrete (A →* A) where
  obj X := Discrete.mk (degree b X.left)
  map f := Discrete.eqToHom (degree_eq b f.left)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Section placing each degree `θ : A →* A` at `(sectionAt b θ y, 𝟙 y)` in the unrestricted
comma fiber over `y : G`. -/
def unrestrictedFiberSection (y : G) :
    Discrete (A →* A) ⥤ CostructuredArrow (evalAll (A := A) (G := G)) y :=
  Discrete.functor fun θ => CostructuredArrow.mk (Y := sectionAt b θ y) (𝟙 y)

/-- `unrestrictedFiberDegree b y` is fully faithful. -/
def unrestrictedFiberDegreeFF (y : G) : (unrestrictedFiberDegree b y).FullyFaithful where
  preimage {X₁ X₂} f :=
    CostructuredArrow.homMk
      (SingleObj.natTrans (X₁.hom ≫ Groupoid.inv X₂.hom) (fun a => by
        have h : degree b X₁.left = degree b X₂.left := Discrete.eq_of_hom f
        have h₁ := map_eq_band b X₁.left a
        rw [h] at h₁
        exact h₁ ▸ map_eq_band b X₂.left a ▸
          b.transport (X₁.hom ≫ Groupoid.inv X₂.hom) (degree b X₂.left a)))
      (by
        change (X₁.hom ≫ Groupoid.inv X₂.hom) ≫ X₂.hom = X₁.hom
        rw [Category.assoc, Groupoid.inv_comp, Category.comp_id])
  map_preimage _ := Subsingleton.elim _ _
  preimage_map {X₁ X₂} g := by
    apply CostructuredArrow.hom_ext
    apply NatTrans.ext
    funext x
    cases x
    have hw : (evalAll (A := A) (G := G)).map g.left ≫ X₂.hom = X₁.hom := CostructuredArrow.w g
    change X₁.hom ≫ Groupoid.inv X₂.hom = (evalAll (A := A) (G := G)).map g.left
    rw [← hw, Category.assoc, Groupoid.comp_inv, Category.comp_id]

/-- The unrestricted comma fiber of evaluation over `y : G` is equivalent to the discrete category
of endomorphisms `Discrete (A →* A)`. -/
def unrestrictedFiberEquiv (y : G) :
    CostructuredArrow (evalAll (A := A) (G := G)) y ≌ Discrete (A →* A) :=
  CategoryTheory.Equivalence.mk
    (unrestrictedFiberDegree b y)
    (unrestrictedFiberSection b y)
    (NatIso.ofComponents
      (fun X => (unrestrictedFiberDegreeFF b y).preimageIso
        (Discrete.eqToIso (degree_section b (degree b X.left) y)).symm)
      (fun _ => (unrestrictedFiberDegreeFF b y).map_injective (Subsingleton.elim _ _)))
    (NatIso.ofComponents
      (fun θ => Discrete.eqToIso (degree_section b θ.as y))
      (fun _ => Subsingleton.elim _ _))

end HigherToposTheory.BandedGroupoidEvaluation
