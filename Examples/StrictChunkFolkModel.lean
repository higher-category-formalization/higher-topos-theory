module

public import Examples.StrictChunkArities
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# The folk simplicial model structure on `Cat` and `BC₂` diagrams (Hub #3400)

Following [Charles Rezk, *A model category for categories*, §3 & §6](https://ncatlab.org/nlab/files/Rezk_ModelCategoryForCategories.pdf)
and [Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400):

1. `FolkCat.{u}` (bundled small categories with functors as morphisms) carries the folk
   `HomotopicalAlgebra.ModelCategory` instance `folkModelCategory`: weak equivalences are
   categorical equivalences, cofibrations are functors injective on objects, fibrations are
   `Outgoing.IsIsofibration`, and trivial fibrations are characterized as surjective fully faithful
   functors (`folkTrivialFibration_iff`). Every object is bifibrant (`folk_isCofibrant`,
   `folk_isFibrant`).
2. `FolkCat.{u}` carries Rezk's `SimplicialCategory` (`EnrichedOrdinaryCategory SSet.{u}`) instance
   `folkSimplicialCategory` with `Map(X, Y) = nerve (Core (X ⥤ Y))`, tensor
   `folkTensor K X = Π₁(K) × X`, and cotensor `folkCotensor K Y = (Π₁(K) ⥤ Y)` with explicit
   representing bijections `folkTensorHomEquiv` and `folkCotensorHomEquiv`, Kan mapping spaces
   (`folkHom_kanComplex`), and cotensor pullback-fibration SM7 compatibility
   (`pullbackCotensorMap_isFibration`, `pullbackCotensorMap_trivialFibration_of_trivFib`,
   `pullbackCotensorMap_trivialFibration_of_trivCof`, `mapFundamentalGroupoid_cofibration`).
3. For the single-object groupoid `BC₂`, ordinary diagrams `BC₂ ⥤ FolkCat.{u}` identify via
   `bc₂DiagramEquiv` with categories carrying a strict `C₂` involution (`StrictC₂Cat.{u}`), and our
   incoming and outgoing padded chunk factorizations from `StrictChunkIncomingFan`,
   `StrictChunkOutgoingFan`, and `StrictChunkArities` lie in the exact folk/projective model classes
   and act via `SSet`-morphisms into `Map(Z₁, Z₂) = nerve (Core (Z₁ ⥤ Z₂))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty MonoidalCategory
open Opposite
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.UnequalComponents.Padding.FolkModel

set_option backward.isDefEq.respectTransparency false

universe u

/-- Bundled small categories equipped with the folk model structure and Rezk's `Core`-nerve
simplicial enrichment. Morphisms `X ⟶ Y` are literal functors `X.Carrier ⥤ Y.Carrier`. -/
structure FolkCat : Type (u + 1) where
  Carrier : Type u
  [cat : SmallCategory Carrier]

attribute [instance] FolkCat.cat

namespace FolkCat

instance category : Category.{u} FolkCat.{u} where
  Hom X Y := X.Carrier ⥤ Y.Carrier
  id X := 𝟭 X.Carrier
  comp f g := f ⋙ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev of (C : Type u) [SmallCategory C] : FolkCat.{u} := ⟨C⟩

/-- Isomorphism of categories between `FolkCat.{u}` and `Cat.{u, u}`. -/
def equivCat : FolkCat.{u} ≌ Cat.{u, u} where
  functor :=
    { obj X := Cat.of X.Carrier
      map f := f.toCatHom }
  inverse :=
    { obj C := ⟨C⟩
      map f := f.toFunctor }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance hasLimitsOfShape {J : Type*} [Category* J] [HasLimitsOfShape J Cat.{u, u}] :
    HasLimitsOfShape J FolkCat.{u} :=
  Adjunction.hasLimitsOfShape_of_equivalence equivCat.{u}.functor

instance hasColimitsOfShape {J : Type*} [Category* J] [HasColimitsOfShape J Cat.{u, u}] :
    HasColimitsOfShape J FolkCat.{u} :=
  Adjunction.hasColimitsOfShape_of_equivalence equivCat.{u}.functor

instance hasFiniteLimits : HasFiniteLimits FolkCat.{u} :=
  ⟨fun _ ↦ inferInstance⟩

instance hasFiniteColimits : HasFiniteColimits FolkCat.{u} :=
  ⟨fun _ ↦ inferInstance⟩

end FolkCat

open FolkCat

/-! ### The folk closed model structure on `FolkCat` -/

def folkWeakEquivalences : MorphismProperty FolkCat.{u} :=
  fun _ _ F ↦ F.IsEquivalence

def folkCofibrations : MorphismProperty FolkCat.{u} :=
  fun _ _ F ↦ Function.Injective F.obj

def folkFibrations : MorphismProperty FolkCat.{u} :=
  fun _ _ F ↦ Outgoing.IsIsofibration F

instance : CategoryWithWeakEquivalences FolkCat.{u} where
  weakEquivalences := folkWeakEquivalences

instance : CategoryWithCofibrations FolkCat.{u} where
  cofibrations := folkCofibrations

instance : CategoryWithFibrations FolkCat.{u} where
  fibrations := folkFibrations

/-- A morphism in `FolkCat` is a trivial fibration (isofibration + categorical equivalence) if and
only if it is surjective on objects and fully faithful. -/
theorem folkTrivialFibration_iff {X Y : FolkCat.{u}} (F : X ⟶ Y) :
    trivialFibrations FolkCat.{u} F ↔
      Function.Surjective F.obj ∧ Nonempty F.FullyFaithful := by
  rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff]
  change (Outgoing.IsIsofibration F ∧ F.IsEquivalence) ↔ _
  constructor
  · rintro ⟨hIso, hEq⟩
    have : F.IsEquivalence := hEq
    refine ⟨fun y ↦ ?_, ⟨Functor.FullyFaithful.ofFullyFaithful F⟩⟩
    obtain ⟨x', hx', _, _⟩ := hIso (F.objObjPreimageIso y)
    exact ⟨x', hx'⟩
  · rintro ⟨hSurj, ⟨ff⟩⟩
    have hFull : F.Full := ff.full
    have hFaith : F.Faithful := ff.faithful
    have hEss : F.EssSurj := ⟨fun y ↦ let ⟨x, hx⟩ := hSurj y; ⟨x, ⟨eqToIso hx⟩⟩⟩
    exact ⟨Outgoing.isofibration_of_surjective_ff F hSurj,
      { full := hFull, faithful := hFaith, essSurj := hEss }⟩

instance folkWeakEquivalences_multiplicative :
    (weakEquivalences FolkCat.{u}).IsMultiplicative where
  id_mem X := inferInstanceAs (𝟭 X.Carrier).IsEquivalence
  comp_mem F G hF hG := by
    have : F.IsEquivalence := hF
    have : G.IsEquivalence := hG
    exact inferInstanceAs (F ⋙ G).IsEquivalence

instance folkWeakEquivalences_twoOutOfThree :
    (weakEquivalences FolkCat.{u}).HasTwoOutOfThreeProperty where
  of_postcomp F G hG hFG := by
    have : G.IsEquivalence := hG
    have : (F ⋙ G).IsEquivalence := hFG
    exact Functor.isEquivalence_of_comp_right F G
  of_precomp F G hF hFG := by
    have : F.IsEquivalence := hF
    have : (F ⋙ G).IsEquivalence := hFG
    exact Functor.isEquivalence_of_comp_left F G

instance folkCofibrations_respectsIso :
    (cofibrations FolkCat.{u}).RespectsIso where
  precomp {X Y Z} F (_ : IsIso F) G (hG : Function.Injective G.obj) := by
    have hF : Function.Injective F.obj := fun x₁ x₂ h ↦ by
      have e₁ := Functor.congr_obj (asIso F).hom_inv_id x₁
      have e₂ := Functor.congr_obj (asIso F).hom_inv_id x₂
      exact e₁.symm.trans ((congrArg (inv F : Y ⟶ X).obj h).trans e₂)
    exact hG.comp hF
  postcomp {X Y Z} G (_ : IsIso G) F (hF : Function.Injective F.obj) := by
    have hG : Function.Injective G.obj := fun x₁ x₂ h ↦ by
      have e₁ := Functor.congr_obj (asIso G).hom_inv_id x₁
      have e₂ := Functor.congr_obj (asIso G).hom_inv_id x₂
      exact e₁.symm.trans ((congrArg (inv G : Z ⟶ Y).obj h).trans e₂)
    exact hG.comp hF

instance folkCofibrations_retract :
    (cofibrations FolkCat.{u}).IsStableUnderRetracts where
  of_retract {A B X Y i j} h hj := by
    intro a₁ a₂ ha
    let sL : A.Carrier ⥤ X.Carrier := h.i.left
    let rL : X.Carrier ⥤ A.Carrier := h.r.left
    let sR : B.Carrier ⥤ Y.Carrier := h.i.right
    have hcomm : i ⋙ sR = sL ⋙ j := h.i.w.symm
    have hret : sL ⋙ rL = 𝟭 A.Carrier := h.left.retract
    have hj_eq : j.obj (sL.obj a₁) = j.obj (sL.obj a₂) :=
      (Functor.congr_obj hcomm.symm a₁).trans
        ((congrArg sR.obj ha).trans (Functor.congr_obj hcomm a₂))
    have hs : sL.obj a₁ = sL.obj a₂ := hj hj_eq
    exact (Functor.congr_obj hret a₁).symm.trans
      ((congrArg rL.obj hs).trans (Functor.congr_obj hret a₂))

instance folkWeakEquivalences_retract :
    (weakEquivalences FolkCat.{u}).IsStableUnderRetracts where
  of_retract {A B X Y F W₀} h hw := by
    have : W₀.IsEquivalence := hw
    let sL : A.Carrier ⥤ X.Carrier := h.i.left
    let rL : X.Carrier ⥤ A.Carrier := h.r.left
    let sR : B.Carrier ⥤ Y.Carrier := h.i.right
    let rR : Y.Carrier ⥤ B.Carrier := h.r.right
    have hiw : sL ⋙ W₀ = F ⋙ sR := h.i.w
    have hrw : W₀ ⋙ rR = rL ⋙ F := h.r.w.symm
    have hL : sL ⋙ rL = 𝟭 A.Carrier := h.left.retract
    have hR : sR ⋙ rR = 𝟭 B.Carrier := h.right.retract
    have hFaith : F.Faithful :=
      { map_injective {a₁ a₂ g₁ g₂} hfg := by
          have hsR : (F ⋙ sR).map g₁ = (F ⋙ sR).map g₂ := congrArg sR.map hfg
          have hW : W₀.map (sL.map g₁) = W₀.map (sL.map g₂) := by
            have c₁ := Functor.congr_hom hiw g₁
            have c₂ := Functor.congr_hom hiw g₂
            change W₀.map (sL.map g₁) = _ at c₁
            change W₀.map (sL.map g₂) = _ at c₂
            rw [c₁, c₂, hsR]
          have hsL : sL.map g₁ = sL.map g₂ := W₀.map_injective hW
          have hrL : (sL ⋙ rL).map g₁ = (sL ⋙ rL).map g₂ := congrArg rL.map hsL
          have d₁ := Functor.congr_hom hL g₁
          have d₂ := Functor.congr_hom hL g₂
          have e₁ : g₁ = eqToHom (Functor.congr_obj hL a₁).symm ≫ (sL ⋙ rL).map g₁ ≫
              eqToHom (Functor.congr_obj hL a₂) := by
            have t := eqToHom (Functor.congr_obj hL a₁).symm ≫=
              (d₁ =≫ eqToHom (Functor.congr_obj hL a₂))
            simpa [Category.assoc] using t.symm
          have e₂ : g₂ = eqToHom (Functor.congr_obj hL a₁).symm ≫ (sL ⋙ rL).map g₂ ≫
              eqToHom (Functor.congr_obj hL a₂) := by
            have t := eqToHom (Functor.congr_obj hL a₁).symm ≫=
              (d₂ =≫ eqToHom (Functor.congr_obj hL a₂))
            simpa [Category.assoc] using t.symm
          rw [e₁, e₂, hrL] }
    have hFull : F.Full :=
      { map_surjective {a₁ a₂} g := by
          let g' : W₀.obj (sL.obj a₁) ⟶ W₀.obj (sL.obj a₂) :=
            eqToHom (Functor.congr_obj hiw a₁) ≫ sR.map g ≫
              eqToHom (Functor.congr_obj hiw a₂).symm
          let u : sL.obj a₁ ⟶ sL.obj a₂ := W₀.preimage g'
          have hu : W₀.map u = g' := W₀.map_preimage g'
          let v : a₁ ⟶ a₂ :=
            eqToHom (Functor.congr_obj hL a₁).symm ≫ rL.map u ≫ eqToHom (Functor.congr_obj hL a₂)
          refine ⟨v, ?_⟩
          have c₁ := Functor.congr_hom hrw.symm u
          have c₂ := Functor.congr_hom hR g
          dsimp [v]
          rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
          change _ ≫ (rL ⋙ F).map u ≫ _ = g
          rw [c₁]
          change _ ≫ (_ ≫ rR.map (W₀.map u) ≫ _) ≫ _ = g
          rw [hu]
          dsimp [g']
          rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
          change _ ≫ (_ ≫ (_ ≫ (sR ⋙ rR).map g ≫ _) ≫ _) ≫ _ = g
          rw [c₂]
          simp }
    have hEss : F.EssSurj :=
      { mem_essImage b :=
          ⟨rL.obj (W₀.objPreimage (sR.obj b)),
            ⟨eqToIso (Functor.congr_obj hrw.symm (W₀.objPreimage (sR.obj b))) ≪≫
              rR.mapIso (W₀.objObjPreimageIso (sR.obj b)) ≪≫
              eqToIso (Functor.congr_obj hR b)⟩⟩ }
    exact ({ full := hFull, faithful := hFaith, essSurj := hEss } : F.IsEquivalence)

/-- General CM4b: functors injective on objects lift against surjective fully faithful functors. -/
theorem folk_lifting_cof_trivFib {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y)
    (hi : cofibrations FolkCat.{u} I) (hp : trivialFibrations FolkCat.{u} P) :
    HasLiftingProperty I P := by
  obtain ⟨hSurj, ⟨ff⟩⟩ := (folkTrivialFibration_iff P).mp hp
  have : P.Full := ff.full
  have : P.Faithful := ff.faithful
  refine ⟨fun {U V} sq ↦ ⟨⟨?_⟩⟩⟩
  have hsq : U ⋙ P = I ⋙ V := sq.w
  open Classical in
  let lObj (b : B.Carrier) : X.Carrier :=
    if h : ∃ a : A.Carrier, I.obj a = b then U.obj h.choose else (hSurj (V.obj b)).choose
  have hq (b : B.Carrier) : P.obj (lObj b) = V.obj b := by
    open Classical in
    dsimp only [lObj]
    split
    · rename_i h
      exact (Functor.congr_obj hsq h.choose).trans (congrArg V.obj h.choose_spec)
    · exact (hSurj (V.obj b)).choose_spec
  let mapLift {b₁ b₂ : B.Carrier} (f : b₁ ⟶ b₂) : lObj b₁ ⟶ lObj b₂ :=
    ff.preimage (eqToHom (hq b₁) ≫ V.map f ≫ eqToHom (hq b₂).symm)
  have hmap {b₁ b₂ : B.Carrier} (f : b₁ ⟶ b₂) :
      P.map (mapLift f) = eqToHom (hq b₁) ≫ V.map f ≫ eqToHom (hq b₂).symm :=
    ff.map_preimage _
  let L : B.Carrier ⥤ X.Carrier :=
    { obj := lObj
      map := @mapLift
      map_id b := P.map_injective (by simp [hmap])
      map_comp f g := P.map_injective (by simp [hmap]) }
  have hLP : L ⋙ P = V :=
    CategoryTheory.Functor.ext hq (fun _ _ f ↦ by simpa [L] using hmap f)
  have hIL_obj (a : A.Carrier) : L.obj (I.obj a) = U.obj a := by
    open Classical in
    have hex : ∃ a' : A.Carrier, I.obj a' = I.obj a := ⟨a, rfl⟩
    change (if h : ∃ a' : A.Carrier, I.obj a' = I.obj a then U.obj h.choose else _) = U.obj a
    rw [dite_eq_left hex]
    exact congrArg U.obj (hi hex.choose_spec)
  have hIL : I ⋙ L = U := by
    refine CategoryTheory.Functor.ext hIL_obj (fun a₁ a₂ f ↦ P.map_injective ?_)
    have hc₁ := Functor.congr_hom hLP (I.map f)
    have hc₂ := Functor.congr_hom hsq f
    have heq₁ : P.map (L.map (I.map f)) =
        eqToHom (hq (I.obj a₁)) ≫ V.map (I.map f) ≫ eqToHom (hq (I.obj a₂)).symm := hc₁
    have heq₂ : P.map (U.map f) =
        eqToHom (Functor.congr_obj hsq a₁) ≫ V.map (I.map f) ≫
          eqToHom (Functor.congr_obj hsq a₂).symm := hc₂
    change P.map (L.map (I.map f)) = P.map (eqToHom (hIL_obj a₁) ≫ U.map f ≫ eqToHom (hIL_obj a₂).symm)
    rw [heq₁, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, heq₂]
    simp
  exact { l := L, fac_left := hIL, fac_right := hLP }

/-- General CM4a: functors injective on objects that are categorical equivalences lift against
every `IsIsofibration`. -/
theorem folk_lifting_trivCof_fib {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y)
    (hi : trivialCofibrations FolkCat.{u} I) (hp : fibrations FolkCat.{u} P) :
    HasLiftingProperty I P := by
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff] at hi
  obtain ⟨hi_inj, hi_eq⟩ := hi
  have : I.IsEquivalence := hi_eq
  let E : A.Carrier ≌ B.Carrier := I.asEquivalence
  refine ⟨fun {U V} sq ↦ ⟨⟨?_⟩⟩⟩
  have hsq : U ⋙ P = I ⋙ V := sq.w
  have choiceAt (b : B.Carrier) :
      ∃ (x : X.Carrier) (hq : P.obj x = V.obj b) (ψ : U.obj (E.inverse.obj b) ≅ x),
        P.mapIso ψ ≪≫ eqToIso hq =
          eqToIso (Functor.congr_obj hsq (E.inverse.obj b)) ≪≫ V.mapIso (E.counitIso.app b) ∧
        ∀ (a : A.Carrier) (ha : I.obj a = b),
          ∃ hx : x = U.obj a,
            ψ = eqToIso (congrArg (fun z ↦ U.obj (E.inverse.obj z)) ha.symm) ≪≫
              U.mapIso (E.unitIso.app a).symm ≪≫ eqToIso hx.symm := by
    open Classical in
    by_cases h : ∃ a : A.Carrier, I.obj a = b
    · have onImg : ∀ (a₀ : A.Carrier) (b₀ : B.Carrier), I.obj a₀ = b₀ →
          ∃ (x : X.Carrier) (hq : P.obj x = V.obj b₀) (ψ : U.obj (E.inverse.obj b₀) ≅ x),
            P.mapIso ψ ≪≫ eqToIso hq =
              eqToIso (Functor.congr_obj hsq (E.inverse.obj b₀)) ≪≫
                V.mapIso (E.counitIso.app b₀) ∧
            ∀ (a : A.Carrier) (ha : I.obj a = b₀),
              ∃ hx : x = U.obj a,
                ψ = eqToIso (congrArg (fun z ↦ U.obj (E.inverse.obj z)) ha.symm) ≪≫
                  U.mapIso (E.unitIso.app a).symm ≪≫ eqToIso hx.symm := by
        rintro a₀ _ rfl
        let ψ₀ : U.obj (E.inverse.obj (I.obj a₀)) ≅ U.obj a₀ := U.mapIso (E.unitIso.app a₀).symm
        have htri : I.map (E.unitIso.inv.app a₀) = E.counitIso.hom.app (I.obj a₀) := by
          have t : I.map (E.unitIso.inv.app a₀) ≫ I.map (E.unitIso.hom.app a₀) ≫
              E.counitIso.hom.app (I.obj a₀) = I.map (E.unitIso.inv.app a₀) ≫ 𝟙 (I.obj a₀) :=
            I.map (E.unitIso.inv.app a₀) ≫= E.functor_unitIso_comp a₀
          simpa [← Category.assoc, ← I.map_comp] using t.symm
        refine ⟨U.obj a₀, Functor.congr_obj hsq a₀, ψ₀, Iso.ext ?_, fun a ha ↦ ?_⟩
        · have hc := Functor.congr_hom hsq (E.unitIso.inv.app a₀)
          dsimp [ψ₀]
          change (U ⋙ P).map (E.unitIso.inv.app a₀) ≫ eqToHom (Functor.congr_obj hsq a₀) = _
          rw [hc]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          change eqToHom _ ≫ V.map (I.map (E.unitIso.inv.app a₀)) = _
          rw [htri]
        · have ea : a = a₀ := hi_inj ha
          subst ea
          exact ⟨rfl, Iso.ext (by simp [ψ₀])⟩
      exact onImg h.choose b h.choose_spec
    · obtain ⟨x, hq, ψ, heq⟩ :=
        hp (eqToIso (Functor.congr_obj hsq (E.inverse.obj b)) ≪≫ V.mapIso (E.counitIso.app b))
      exact ⟨x, hq, ψ, heq, fun a ha ↦ False.elim (h ⟨a, ha⟩)⟩
  let lObj (b : B.Carrier) : X.Carrier := (choiceAt b).choose
  let hq (b : B.Carrier) : P.obj (lObj b) = V.obj b := (choiceAt b).choose_spec.choose
  let ψ (b : B.Carrier) : U.obj (E.inverse.obj b) ≅ lObj b :=
    (choiceAt b).choose_spec.choose_spec.choose
  have hψP (b : B.Carrier) :
      P.mapIso (ψ b) ≪≫ eqToIso (hq b) =
        eqToIso (Functor.congr_obj hsq (E.inverse.obj b)) ≪≫ V.mapIso (E.counitIso.app b) :=
    (choiceAt b).choose_spec.choose_spec.choose_spec.1
  have hψI (a : A.Carrier) :
      ∃ hx : lObj (I.obj a) = U.obj a,
        ψ (I.obj a) = U.mapIso (E.unitIso.app a).symm ≪≫ eqToIso hx.symm := by
    obtain ⟨hx, hIso⟩ := (choiceAt (I.obj a)).choose_spec.choose_spec.choose_spec.2 a rfl
    exact ⟨hx, by simpa using hIso⟩
  let L : B.Carrier ⥤ X.Carrier :=
    { obj := lObj
      map {b₁ b₂} f := (ψ b₁).inv ≫ U.map (E.inverse.map f) ≫ (ψ b₂).hom
      map_id _ := by simp
      map_comp _ _ := by simp }
  have hIL : I ⋙ L = U := by
    refine CategoryTheory.Functor.ext (fun a ↦ (hψI a).choose) (fun a₁ a₂ f ↦ ?_)
    have h₁ : (ψ (I.obj a₁)).inv =
        eqToHom (hψI a₁).choose ≫ U.map (E.unitIso.hom.app a₁) := by
      have t := congrArg Iso.inv (hψI a₁).choose_spec
      simpa using t
    have h₂ : (ψ (I.obj a₂)).hom =
        U.map (E.unitIso.inv.app a₂) ≫ eqToHom (hψI a₂).choose.symm := by
      have t := congrArg Iso.hom (hψI a₂).choose_spec
      simpa using t
    change (ψ (I.obj a₁)).inv ≫ U.map (E.inverse.map (I.map f)) ≫ (ψ (I.obj a₂)).hom =
      eqToHom (hψI a₁).choose ≫ U.map f ≫ eqToHom (hψI a₂).choose.symm
    rw [h₁, h₂]
    simp only [Category.assoc]
    have hnat : E.unitIso.hom.app a₁ ≫ E.inverse.map (I.map f) ≫ E.unitIso.inv.app a₂ = f := by
      have t : (f ≫ E.unitIso.hom.app a₂) ≫ E.unitIso.inv.app a₂ =
          (E.unitIso.hom.app a₁ ≫ E.inverse.map (I.map f)) ≫ E.unitIso.inv.app a₂ :=
        E.unitIso.hom.naturality f =≫ E.unitIso.inv.app a₂
      have hid : E.unitIso.hom.app a₂ ≫ E.unitIso.inv.app a₂ = 𝟙 a₂ := Iso.hom_inv_id_app _ _
      rw [Category.assoc, hid, Category.comp_id, Category.assoc] at t
      exact t.symm
    congr 1
    rw [← Category.assoc (U.map (E.inverse.map (I.map f))), ← Functor.map_comp,
      ← Category.assoc (U.map (E.unitIso.hom.app a₁)), ← Functor.map_comp, hnat]
  have hLP : L ⋙ P = V := by
    refine CategoryTheory.Functor.ext hq (fun b₁ b₂ f ↦ ?_)
    have hP_hom (b : B.Carrier) :
        P.map (ψ b).hom =
          eqToHom (Functor.congr_obj hsq (E.inverse.obj b)) ≫
            V.map (E.counitIso.hom.app b) ≫ eqToHom (hq b).symm := by
      have e := congrArg Iso.hom (hψP b)
      simpa [Category.assoc] using (e =≫ eqToHom (hq b).symm)
    have hP_inv (b : B.Carrier) :
        P.map (ψ b).inv =
          eqToHom (hq b) ≫ V.map (E.counitIso.inv.app b) ≫
            eqToHom (Functor.congr_obj hsq (E.inverse.obj b)).symm := by
      have e := congrArg Iso.inv (hψP b)
      simpa [Category.assoc] using (eqToHom (hq b) ≫= e)
    have hUP : P.map (U.map (E.inverse.map f)) =
        eqToHom (Functor.congr_obj hsq (E.inverse.obj b₁)) ≫
          V.map (I.map (E.inverse.map f)) ≫
          eqToHom (Functor.congr_obj hsq (E.inverse.obj b₂)).symm :=
      Functor.congr_hom hsq (E.inverse.map f)
    have hnat :
        E.counitIso.inv.app b₁ ≫ I.map (E.inverse.map f) ≫ E.counitIso.hom.app b₂ = f := by
      have t : E.counitIso.inv.app b₁ ≫ I.map (E.inverse.map f) ≫ E.counitIso.hom.app b₂ =
          E.counitIso.inv.app b₁ ≫ E.counitIso.hom.app b₁ ≫ f :=
        E.counitIso.inv.app b₁ ≫= E.counitIso.hom.naturality f
      simpa [← Category.assoc] using t
    change P.map ((ψ b₁).inv ≫ U.map (E.inverse.map f) ≫ (ψ b₂).hom) =
      eqToHom (hq b₁) ≫ V.map f ≫ eqToHom (hq b₂).symm
    rw [Functor.map_comp, Functor.map_comp, hP_inv b₁, hP_hom b₂, hUP]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    conv_rhs => rw [← hnat]
    simp only [Functor.map_comp, Category.assoc]
  exact { l := L, fac_left := hIL, fac_right := hLP }

/-! ### Walking-isomorphism test and raw CM5a/CM5b factorizations on `FolkCat` -/

section Factorizations

/-- Indiscrete two-object groupoid in `Type u` (walking isomorphism). -/
abbrev WalkingIso : Type u := ULift.{u} Bool

instance walkingIsoGroupoid : Groupoid.{u} WalkingIso.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

def walkingIsoSource : FolkCat.of (Discrete PUnit.{u + 1}) ⟶ FolkCat.of WalkingIso.{u} where
  obj _ := ⟨false⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

theorem walkingIsoSource_mem_trivCof : trivialCofibrations FolkCat.{u} walkingIsoSource.{u} := by
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff]
  refine ⟨fun x y _ ↦ by rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rfl, ?_⟩
  let eqv : Discrete PUnit.{u + 1} ≌ WalkingIso.{u} :=
    { functor := walkingIsoSource.{u}
      inverse :=
        { obj _ := ⟨PUnit.unit⟩, map _ := 𝟙 _, map_id _ := rfl,
          map_comp _ _ := (Category.id_comp _).symm }
      unitIso := Iso.refl _
      counitIso := NatIso.ofComponents (fun _ ↦ ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩)
        (fun _ ↦ rfl)
      functor_unitIso_comp _ := rfl }
  exact eqv.isEquivalence_functor

/-- Right lifting against the walking-isomorphism endpoint characterizes `folkFibrations`,
yielding retract stability directly from `(trivialCofibrations).rlp = fibrations`. -/
theorem folkFibrations_eq_rlp :
    fibrations FolkCat.{u} = (trivialCofibrations FolkCat.{u}).rlp := by
  ext X Y P
  constructor
  · intro hp A B I hi
    exact folk_lifting_trivCof_fib I P hi hp
  · intro hrlp
    have hlift : HasLiftingProperty walkingIsoSource.{u} P :=
      hrlp walkingIsoSource.{u} walkingIsoSource_mem_trivCof
    intro k l e
    let U : FolkCat.of (Discrete PUnit.{u + 1}) ⟶ X :=
      { obj _ := k, map _ := 𝟙 k, map_id _ := rfl, map_comp _ _ := (Category.id_comp _).symm }
    let vObj : WalkingIso.{u} → Y.Carrier
      | ⟨false⟩ => P.obj k
      | ⟨true⟩ => l
    let vHom : ∀ a b : WalkingIso.{u}, vObj a ⟶ vObj b
      | ⟨false⟩, ⟨false⟩ => 𝟙 (P.obj k)
      | ⟨false⟩, ⟨true⟩ => e.hom
      | ⟨true⟩, ⟨false⟩ => e.inv
      | ⟨true⟩, ⟨true⟩ => 𝟙 l
    let V : FolkCat.of WalkingIso.{u} ⟶ Y :=
      { obj := vObj
        map {a b} _ := vHom a b
        map_id a := by rcases a with ⟨_ | _⟩ <;> rfl
        map_comp {a b c} _ _ := by
          rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
            rcases c with ⟨_ | _⟩ <;>
            simp [vHom, vObj] }
    have sq : CommSq U walkingIsoSource.{u} P V :=
      ⟨CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        change P.map (𝟙 k) = 𝟙 (P.obj k) ≫ 𝟙 (P.obj k) ≫ 𝟙 (P.obj k); simp)⟩
    have : sq.HasLift := hlift.sq_hasLift sq
    let L : WalkingIso.{u} ⥤ X.Carrier := sq.lift
    have hk : L.obj ⟨false⟩ = k := Functor.congr_obj sq.fac_left ⟨PUnit.unit⟩
    have hl : P.obj (L.obj ⟨true⟩) = l := Functor.congr_obj sq.fac_right ⟨true⟩
    let stepIso : L.obj ⟨false⟩ ≅ L.obj ⟨true⟩ :=
      L.mapIso ⟨(PUnit.unit : (⟨false⟩ : WalkingIso.{u}) ⟶ ⟨true⟩), PUnit.unit, rfl, rfl⟩
    let d : k ≅ L.obj ⟨true⟩ := eqToIso hk.symm ≪≫ stepIso
    refine ⟨L.obj ⟨true⟩, hl, d, Iso.ext ?_⟩
    have hfac := Functor.congr_hom sq.fac_right
      (X := (⟨false⟩ : WalkingIso.{u})) (Y := ⟨true⟩) PUnit.unit
    dsimp [d, stepIso]
    rw [Functor.map_comp, eqToHom_map, Category.assoc]
    change eqToHom (congrArg P.obj hk.symm) ≫
      ((sq.lift ≫ P).map (PUnit.unit : (⟨false⟩ : WalkingIso.{u}) ⟶ ⟨true⟩) ≫ eqToHom hl) = e.hom
    rw [hfac]
    simp [V, vHom]

instance folkFibrations_retract :
    (fibrations FolkCat.{u}).IsStableUnderRetracts := by
  rw [folkFibrations_eq_rlp]
  infer_instance

/-- Raw CM5b middle category `X ⊕ Y` with target homs. -/
structure RawCofMiddle {X Y : FolkCat.{u}} (F : X ⟶ Y) where
  val : X.Carrier ⊕ Y.Carrier

def rawCofProjObj {X Y : FolkCat.{u}} (F : X ⟶ Y) : RawCofMiddle F → Y.Carrier
  | ⟨.inl x⟩ => F.obj x
  | ⟨.inr y⟩ => y

instance rawCofMiddleCategory {X Y : FolkCat.{u}} (F : X ⟶ Y) :
    SmallCategory (RawCofMiddle F) where
  Hom a b := rawCofProjObj F a ⟶ rawCofProjObj F b
  id a := 𝟙 (rawCofProjObj F a)
  comp g h := g ≫ h

instance folkHasFactorizationCofTrivFib :
    HasFactorization (cofibrations FolkCat.{u}) (trivialFibrations FolkCat.{u}) where
  nonempty_mapFactorizationData {X Y} F := by
    let Z : FolkCat.{u} := FolkCat.of (RawCofMiddle F)
    let i : X ⟶ Z :=
      { obj x := ⟨.inl x⟩
        map g := F.map g }
    let p : Z ⟶ Y :=
      { obj z := rawCofProjObj F z
        map g := g }
    have hi : cofibrations FolkCat.{u} i := fun _ _ h ↦
      Sum.inl.inj (congrArg RawCofMiddle.val h)
    have hp : trivialFibrations FolkCat.{u} p :=
      (folkTrivialFibration_iff p).mpr
        ⟨fun y ↦ ⟨⟨.inr y⟩, rfl⟩,
          ⟨{ preimage g := g, map_preimage _ := rfl, preimage_map _ := rfl }⟩⟩
    exact ⟨{ Z := Z, i := i, p := p, fac := rfl, hi := hi, hp := hp }⟩

/-- Raw CM5a middle category `X ⊕ {(x, y, φ : F(x) ≅ y)}` with source homs. -/
structure RawTrivCofMiddle {X Y : FolkCat.{u}} (F : X ⟶ Y) where
  val : X.Carrier ⊕ (Σ (x : X.Carrier) (y : Y.Carrier), F.obj x ≅ y)

def rawTrivCofBase {X Y : FolkCat.{u}} {F : X ⟶ Y} : RawTrivCofMiddle F → X.Carrier
  | ⟨.inl x⟩ => x
  | ⟨.inr ⟨x, _, _⟩⟩ => x

def rawTrivCofTarget {X Y : FolkCat.{u}} {F : X ⟶ Y} : RawTrivCofMiddle F → Y.Carrier
  | ⟨.inl x⟩ => F.obj x
  | ⟨.inr ⟨_, y, _⟩⟩ => y

def rawTrivCofIso {X Y : FolkCat.{u}} {F : X ⟶ Y} :
    ∀ z : RawTrivCofMiddle F, F.obj (rawTrivCofBase z) ≅ rawTrivCofTarget z
  | ⟨.inl x⟩ => Iso.refl (F.obj x)
  | ⟨.inr ⟨_, _, φ⟩⟩ => φ

instance rawTrivCofMiddleCategory {X Y : FolkCat.{u}} (F : X ⟶ Y) :
    SmallCategory (RawTrivCofMiddle F) where
  Hom a b := rawTrivCofBase a ⟶ rawTrivCofBase b
  id a := 𝟙 (rawTrivCofBase a)
  comp g h := g ≫ h

instance folkHasFactorizationTrivCofFib :
    HasFactorization (trivialCofibrations FolkCat.{u}) (fibrations FolkCat.{u}) where
  nonempty_mapFactorizationData {X Y} F := by
    let Z : FolkCat.{u} := FolkCat.of (RawTrivCofMiddle F)
    let i : X ⟶ Z :=
      { obj x := ⟨.inl x⟩
        map g := g }
    let r : RawTrivCofMiddle F ⥤ X.Carrier :=
      { obj z := rawTrivCofBase z
        map g := g }
    let p : Z ⟶ Y :=
      { obj z := rawTrivCofTarget z
        map {a b} g := (rawTrivCofIso a).inv ≫ F.map g ≫ (rawTrivCofIso b).hom
        map_id a := by
          change (rawTrivCofIso a).inv ≫ F.map (𝟙 (rawTrivCofBase a)) ≫
            (rawTrivCofIso a).hom = 𝟙 (rawTrivCofTarget a)
          simp
        map_comp {a b c} g h := by
          change (rawTrivCofIso a).inv ≫ F.map (g ≫ h) ≫ (rawTrivCofIso c).hom =
            ((rawTrivCofIso a).inv ≫ F.map g ≫ (rawTrivCofIso b).hom) ≫
              ((rawTrivCofIso b).inv ≫ F.map h ≫ (rawTrivCofIso c).hom)
          simp }
    let eqv : X.Carrier ≌ RawTrivCofMiddle F :=
      { functor := i
        inverse := r
        unitIso := Iso.refl _
        counitIso := NatIso.ofComponents
          (fun z ↦
            { hom := (𝟙 (rawTrivCofBase z) : (⟨.inl (rawTrivCofBase z)⟩ : RawTrivCofMiddle F) ⟶ z)
              inv := (𝟙 (rawTrivCofBase z) : z ⟶ ⟨.inl (rawTrivCofBase z)⟩)
              hom_inv_id := Category.id_comp _
              inv_hom_id := Category.id_comp _ })
          (fun {a b} g ↦ by
            exact (Category.comp_id (g : rawTrivCofBase a ⟶ rawTrivCofBase b)).trans
              (Category.id_comp _).symm)
        functor_unitIso_comp _ := Category.id_comp _ }
    have hi : trivialCofibrations FolkCat.{u} i := by
      rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff]
      refine ⟨fun _ _ h ↦ Sum.inl.inj (congrArg RawTrivCofMiddle.val h), ?_⟩
      change i.IsEquivalence
      exact eqv.isEquivalence_functor
    have hp : fibrations FolkCat.{u} p := by
      intro z y e
      let z' : RawTrivCofMiddle F := ⟨.inr ⟨rawTrivCofBase z, y, rawTrivCofIso z ≪≫ e⟩⟩
      let d : z ≅ z' :=
        { hom := (𝟙 (rawTrivCofBase z) : z ⟶ z')
          inv := (𝟙 (rawTrivCofBase z) : z' ⟶ z)
          hom_inv_id := Category.id_comp _
          inv_hom_id := Category.id_comp _ }
      refine ⟨z', rfl, d, Iso.ext ?_⟩
      change ((rawTrivCofIso z).inv ≫ F.map (𝟙 (rawTrivCofBase z)) ≫
        (rawTrivCofIso z ≪≫ e).hom) ≫ 𝟙 y = e.hom
      simp
    have hfac : i ≫ p = F :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ g ↦ by
        change 𝟙 _ ≫ F.map g ≫ 𝟙 _ = 𝟙 _ ≫ F.map g ≫ 𝟙 _
        rfl)
    exact ⟨{ Z := Z, i := i, p := p, fac := hfac, hi := hi, hp := hp }⟩

end Factorizations

/-- The complete folk `ModelCategory` instance on `FolkCat.{u}`. -/
noncomputable instance folkModelCategory : ModelCategory FolkCat.{u} where
  cm4a i p _ _ _ :=
    folk_lifting_trivCof_fib i p (mem_trivialCofibrations i) (fibration_iff p |>.mp inferInstance)
  cm4b i p _ _ _ :=
    folk_lifting_cof_trivFib i p (cofibration_iff i |>.mp inferInstance) (mem_trivialFibrations p)

/-- Every category is cofibrant in the folk model structure on `Cat`. -/
theorem folk_isCofibrant (X : FolkCat.{u}) : IsCofibrant X := by
  let initObj : FolkCat.{u} := FolkCat.of (Discrete PEmpty.{u + 1})
  have hInit : IsInitial initObj :=
    IsInitial.ofUniqueHom
      (fun Y ↦
        { obj x := x.as.elim, map {x _} _ := x.as.elim, map_id x := x.as.elim,
          map_comp {x _ _} _ _ := x.as.elim })
      (fun Y m ↦ CategoryTheory.Functor.ext (fun x ↦ x.as.elim) (fun x _ _ ↦ x.as.elim))
  rw [isCofibrant_iff_of_isInitial (hInit.to X) hInit, cofibration_iff]
  intro x
  exact x.as.elim

/-- Every category is fibrant in the folk model structure on `Cat`. -/
theorem folk_isFibrant (X : FolkCat.{u}) : IsFibrant X := by
  let termObj : FolkCat.{u} := FolkCat.of (Discrete PUnit.{u + 1})
  have hSubHom : ∀ (a b : Discrete PUnit.{u + 1}), Subsingleton (a ⟶ b) := by
    rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact ⟨fun a b ↦ by rcases a with ⟨⟨_⟩⟩; rcases b with ⟨⟨_⟩⟩; rfl⟩
  have hTerm : IsTerminal termObj :=
    IsTerminal.ofUniqueHom
      (fun Y ↦
        { obj _ := ⟨PUnit.unit⟩, map _ := 𝟙 _, map_id _ := rfl,
          map_comp _ _ := (Category.id_comp _).symm })
      (fun Y m ↦ CategoryTheory.Functor.ext
        (fun x ↦ by cases m.obj x; rfl)
        (fun x y _ ↦ (hSubHom (m.obj x) (m.obj y)).elim _ _))
  rw [isFibrant_iff_of_isTerminal (hTerm.from X) hTerm, fibration_iff]
  intro x y e
  have hy : (hTerm.from X).obj x = y := by
    rcases (hTerm.from X).obj x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rfl
  exact ⟨x, hy, Iso.refl x, Iso.ext ((hSubHom _ _).elim _ _)⟩

/-! ### Rezk's simplicial enrichment `Map(X, Y) = nerve (Core (X ⥤ Y))`, tensor, and cotensor -/

/-- Horizontal composition on functor cores (`Core (X ⥤ Y) × Core (Y ⥤ Z) ⥤ Core (X ⥤ Z)`). -/
def coreComp (X Y Z : FolkCat.{u}) :
    Core (X.Carrier ⥤ Y.Carrier) × Core (Y.Carrier ⥤ Z.Carrier) ⥤ Core (X.Carrier ⥤ Z.Carrier) where
  obj p := ⟨p.1.of ⋙ p.2.of⟩
  map a := ⟨NatIso.hcomp a.1.iso a.2.iso⟩
  map_id p := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change (NatTrans.hcomp (𝟙 p.1.of) (𝟙 p.2.of)).app x = 𝟙 (p.2.of.obj (p.1.of.obj x))
    rw [NatTrans.hcomp_app]
    simp
  map_comp {p q r} a b := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change (NatTrans.hcomp (a.1.iso.hom ≫ b.1.iso.hom) (a.2.iso.hom ≫ b.2.iso.hom)).app x =
      (NatTrans.hcomp a.1.iso.hom a.2.iso.hom).app x ≫
        (NatTrans.hcomp b.1.iso.hom b.2.iso.hom).app x
    rw [NatTrans.hcomp_app, NatTrans.hcomp_app, NatTrans.hcomp_app]
    simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [← Category.assoc (b.2.iso.hom.app (p.1.of.obj x)),
      ← b.2.iso.hom.naturality (a.1.iso.hom.app x), Category.assoc]

/-- Rezk's §6 simplicial category structure on `FolkCat.{u}` with
`Map(X, Y) = nerve (Core (X ⥤ Y))`. -/
noncomputable instance folkSimplicialCategory : SimplicialCategory FolkCat.{u} where
  Hom X Y := nerve (Core (X.Carrier ⥤ Y.Carrier))
  id X :=
    { app _ := ↾fun _ ↦ (CategoryTheory.Functor.const _).obj ⟨𝟭 X.Carrier⟩
      naturality _ _ _ := rfl }
  comp X Y Z :=
    { app _ := ↾fun p ↦ p.1.prod' p.2 ⋙ coreComp X Y Z
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro _
        rfl }
  id_comp X Y := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro α
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change (NatTrans.hcomp (𝟙 (𝟭 X.Carrier)) (α.map f).iso.hom).app x = (α.map f).iso.hom.app x
    rw [NatTrans.hcomp_app]
    simp
  comp_id X Y := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro α
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change (NatTrans.hcomp (α.map f).iso.hom (𝟙 (𝟭 Y.Carrier))).app x = (α.map f).iso.hom.app x
    rw [NatTrans.hcomp_app]
    simp
  assoc W₀ X Y Z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨α, β, γ⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change (NatTrans.hcomp (NatTrans.hcomp (α.map f).iso.hom (β.map f).iso.hom) (γ.map f).iso.hom).app x =
      (NatTrans.hcomp (α.map f).iso.hom (NatTrans.hcomp (β.map f).iso.hom (γ.map f).iso.hom)).app x
    rw [NatTrans.hcomp_app, NatTrans.hcomp_app, NatTrans.hcomp_app, NatTrans.hcomp_app]
    simp
  homEquiv {X Y} :=
    { toFun F :=
        { app _ := ↾fun _ ↦ (CategoryTheory.Functor.const _).obj ⟨F⟩
          naturality _ _ _ := rfl }
      invFun η := ((η.app (op ⦋0⦌) PUnit.unit).obj 0).of
      left_inv _ := rfl
      right_inv η := by
        apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        rintro ⟨⟩
        have hDeg : η.app n PUnit.unit =
            (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.monotone.functor ⋙
              (η.app (op ⦋0⦌) PUnit.unit) := by
          have hnat := ConcreteCategory.congr_hom
            (η.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit
          change (η.app n) PUnit.unit = _ at hnat
          exact hnat
        rw [hDeg]
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
        apply Core.hom_ext
        have hmap : ((SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.monotone.functor ⋙
            (η.app (op ⦋0⦌) PUnit.unit)).map f = 𝟙 ((η.app (op ⦋0⦌) PUnit.unit).obj 0) := by
          change (η.app (op ⦋0⦌) PUnit.unit).map (𝟙 (0 : Fin 1)) = _
          exact (η.app (op ⦋0⦌) PUnit.unit).map_id 0
        rw [hmap]
        simp }
  homEquiv_id _ := rfl
  homEquiv_comp {X Y Z} F G := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j _ ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    change 𝟙 (G.obj (F.obj x)) = (NatTrans.hcomp (NatTrans.id F) (NatTrans.id G)).app x
    rw [NatTrans.hcomp_app]
    simp

/-- The nerve of any small groupoid is a Kan complex (HTT Proposition 1.2.5.1). -/
theorem nerve_kanComplex (G : Type u) [Groupoid.{u} G] : (nerve G).KanComplex := by
  rw [LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid]
  refine ⟨inferInstance, ⟨fun {x y} f ↦ ?_⟩⟩
  let eqv : (nerve G).HomotopyCategory ≌ G :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of G))
  have : IsIso (eqv.functor.map f) := inferInstance
  exact isIso_of_reflects_iso f eqv.functor

/-- Every simplicial mapping space `Map(X, Y) = nerve (Core (X ⥤ Y))` is a Kan complex
(the nerve of a groupoid is a Kan complex). -/
instance folkHom_kanComplex (X Y : FolkCat.{u}) : (X ⟶[SSet.{u}] Y).KanComplex :=
  nerve_kanComplex (Core (X.Carrier ⥤ Y.Carrier))

/-- Functors from any groupoid `G` into `Core C` biject with functors `G ⥤ C`. -/
def groupoidCoreFunctorEquiv (G : Type u) [Groupoid.{u} G] (C : Type u) [SmallCategory C] :
    (G ⥤ Core C) ≃ (G ⥤ C) where
  toFun F := F ⋙ Core.inclusion C
  invFun F := Core.functorToCore F
  left_inv F := CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Core.hom_ext (by simp [Core.functorToCore, Core.inclusion]))
  right_inv F := CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp [Core.functorToCore, Core.inclusion])

/-- Rezk's simplicial tensor `Π₁(K) × X` on `FolkCat.{u}`. -/
def folkTensor (K : SSet.{u}) (X : FolkCat.{u}) : FolkCat.{u} :=
  FolkCat.of (K.FundamentalGroupoid × X.Carrier)

/-- Rezk's simplicial cotensor `Π₁(K) ⥤ Y` on `FolkCat.{u}`. -/
def folkCotensor (K : SSet.{u}) (Y : FolkCat.{u}) : FolkCat.{u} :=
  FolkCat.of (K.FundamentalGroupoid ⥤ Y.Carrier)

/-- Explicit currying bijection `(C ⥤ D ⥤ E) ≃ (C × D ⥤ E)` for small categories. -/
def functorCurryEquiv (C D E : Type u) [SmallCategory C] [SmallCategory D] [SmallCategory E] :
    (C ⥤ D ⥤ E) ≃ (C × D ⥤ E) where
  toFun := (CategoryTheory.Functor.uncurry (C := C) (D := D) (E := E)).obj
  invFun := (CategoryTheory.Functor.curry (C := C) (D := D) (E := E)).obj
  left_inv F := CategoryTheory.Functor.ext
    (fun c ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun d₁ d₂ f ↦ by
      dsimp [CategoryTheory.Functor.curry, CategoryTheory.Functor.curryObj,
        CategoryTheory.Functor.uncurry]
      simp))
    (fun c₁ c₂ f ↦ by
      apply NatTrans.ext
      funext d
      dsimp [CategoryTheory.Functor.curry, CategoryTheory.Functor.curryObj,
        CategoryTheory.Functor.uncurry]
      simp)
  right_inv G := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q f ↦ by
    change G.map ((f.1, 𝟙 p.2) : p ⟶ (q.1, p.2)) ≫ G.map ((𝟙 q.1, f.2) : (q.1, p.2) ⟶ q) =
      𝟙 _ ≫ G.map f ≫ 𝟙 _
    rw [← G.map_comp]
    change G.map ((f.1 ≫ 𝟙 q.1, 𝟙 p.2 ≫ f.2) : p ⟶ q) = 𝟙 _ ≫ G.map f ≫ 𝟙 _
    simp)

/-- Representing bijection `(K ⟶ Map(X, Y)) ≃ (Π₁(K) × X ⟶ Y)` for Rezk's simplicial tensor. -/
noncomputable def folkTensorHomEquiv (K : SSet.{u}) (X Y : FolkCat.{u}) :
    (K ⟶ (X ⟶[SSet.{u}] Y)) ≃ (folkTensor K X ⟶ Y) := by
  let e₁ : (K ⟶ nerve (Core (X.Carrier ⥤ Y.Carrier))) ≃
      (SSet.hoFunctor.obj K ⟶ Cat.of (Core (X.Carrier ⥤ Y.Carrier))) :=
    (Adjunction.homEquiv nerveAdjunction K (Cat.of (Core (X.Carrier ⥤ Y.Carrier)))).symm
  let e₂ : (SSet.hoFunctor.obj K ⟶ Cat.of (Core (X.Carrier ⥤ Y.Carrier))) ≃
      ((SSet.truncation 2).obj K).HomotopyCategory ⥤ Core (X.Carrier ⥤ Y.Carrier) :=
    Cat.Hom.equivFunctor _ _
  let e₃ : (((SSet.truncation 2).obj K).HomotopyCategory ⥤ Core (X.Carrier ⥤ Y.Carrier)) ≃
      (FreeGroupoid ((SSet.truncation 2).obj K).HomotopyCategory ⥤
        Core (X.Carrier ⥤ Y.Carrier)) :=
    FreeGroupoid.functorEquiv.symm
  let isoFG := SSet.Truncated.FundamentalGroupoid.isoCatFreeGroupoid ((SSet.truncation 2).obj K)
  let e₄ : (FreeGroupoid ((SSet.truncation 2).obj K).HomotopyCategory ⥤
        Core (X.Carrier ⥤ Y.Carrier)) ≃
      (K.FundamentalGroupoid ⥤ Core (X.Carrier ⥤ Y.Carrier)) :=
    { toFun F := isoFG.functor ⋙ F
      invFun G := isoFG.inverse ⋙ G
      left_inv F := by
        change (isoFG.inverse ⋙ isoFG.functor) ⋙ F = F
        rw [isoFG.counit_eq]
        rfl
      right_inv G := by
        change (isoFG.functor ⋙ isoFG.inverse) ⋙ G = G
        rw [show isoFG.functor ⋙ isoFG.inverse = 𝟭 _ from isoFG.unit_eq.symm]
        rfl }
  let e₅ := groupoidCoreFunctorEquiv K.FundamentalGroupoid (X.Carrier ⥤ Y.Carrier)
  let e₆ := functorCurryEquiv K.FundamentalGroupoid X.Carrier Y.Carrier
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))

/-- Representing bijection `(K ⟶ Map(X, Y)) ≃ (X ⟶ (Π₁(K) ⥤ Y))` for Rezk's simplicial cotensor. -/
noncomputable def folkCotensorHomEquiv (K : SSet.{u}) (X Y : FolkCat.{u}) :
    (K ⟶ (X ⟶[SSet.{u}] Y)) ≃ (X ⟶ folkCotensor K Y) := by
  let swapL : X.Carrier × K.FundamentalGroupoid ⥤ K.FundamentalGroupoid × X.Carrier :=
    { obj p := (p.2, p.1), map f := (f.2, f.1) }
  let swapR : K.FundamentalGroupoid × X.Carrier ⥤ X.Carrier × K.FundamentalGroupoid :=
    { obj p := (p.2, p.1), map f := (f.2, f.1) }
  let swapEquiv : (K.FundamentalGroupoid × X.Carrier ⥤ Y.Carrier) ≃
      (X.Carrier × K.FundamentalGroupoid ⥤ Y.Carrier) :=
    { toFun F := swapL ⋙ F
      invFun G := swapR ⋙ G
      left_inv F := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [swapL, swapR])
      right_inv G := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [swapL, swapR]) }
  exact (folkTensorHomEquiv K X Y).trans
    (swapEquiv.trans (functorCurryEquiv X.Carrier K.FundamentalGroupoid Y.Carrier).symm)

/-! ### Cotensor pullback-fibration (SM7) on `FolkCat` -/

section PullbackCotensor

/-- Explicit pullback category `(B ⥤ X) ×_{(A ⥤ Y)} (A ⥤ X)` for a functor `I : A ⥤ B` and a
functor `P : X ⥤ Y`. -/
structure FunctorPullback {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y) where
  fst : A.Carrier ⥤ X.Carrier
  snd : B.Carrier ⥤ Y.Carrier
  comm : fst ⋙ P = I ⋙ snd

structure FunctorPullbackHom {A B X Y : FolkCat.{u}} {I : A ⟶ B} {P : X ⟶ Y}
    (u v : FunctorPullback I P) where
  fst : u.fst ⟶ v.fst
  snd : u.snd ⟶ v.snd
  comm : ∀ a : A.Carrier,
    P.map (fst.app a) ≫ eqToHom (Functor.congr_obj v.comm a) =
      eqToHom (Functor.congr_obj u.comm a) ≫ snd.app (I.obj a)

@[ext]
theorem FunctorPullbackHom.ext {A B X Y : FolkCat.{u}} {I : A ⟶ B} {P : X ⟶ Y}
    {u v : FunctorPullback I P} {α β : FunctorPullbackHom u v}
    (h1 : α.fst = β.fst) (h2 : α.snd = β.snd) : α = β := by
  cases α; cases β; cases h1; cases h2; rfl

instance functorPullbackCategory {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y) :
    SmallCategory (FunctorPullback I P) where
  Hom := FunctorPullbackHom
  id u := ⟨𝟙 u.fst, 𝟙 u.snd, fun a ↦ by simp⟩
  comp α β := ⟨α.fst ≫ β.fst, α.snd ≫ β.snd, fun a ↦ by
    simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [β.comm a, ← Category.assoc (P.map (α.fst.app a)), α.comm a, Category.assoc]⟩
  id_comp _ := FunctorPullbackHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := FunctorPullbackHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := FunctorPullbackHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The pullback-cotensor comparison functor `(B ⥤ X) ⥤ (A ⥤ X) ×_{(A ⥤ Y)} (B ⥤ Y)`. -/
def pullbackCotensorMap {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y) :
    FolkCat.of (B.Carrier ⥤ X.Carrier) ⟶ FolkCat.of (FunctorPullback I P) where
  obj F := ⟨I ⋙ F, F ⋙ P, rfl⟩
  map {F G} η := ⟨Functor.whiskerLeft I η, Functor.whiskerRight η P, fun a ↦ by
    change P.map (η.app (I.obj a)) ≫ 𝟙 _ = 𝟙 _ ≫ P.map (η.app (I.obj a)); simp⟩
  map_id _ := FunctorPullbackHom.ext (by ext; rfl) (by
    apply NatTrans.ext; funext b; change P.map (𝟙 _) = 𝟙 _; simp)
  map_comp _ _ := FunctorPullbackHom.ext (by ext; rfl) (by
    apply NatTrans.ext; funext b; change P.map (_ ≫ _) = P.map _ ≫ P.map _; simp)

/-- SM7 (fibration clause): if `I : A ⟶ B` is a folk cofibration (injective on objects) and
`P : X ⟶ Y` is a folk fibration (isofibration), then the pullback-cotensor map
`(B ⥤ X) ⟶ (A ⥤ X) ×_{(A ⥤ Y)} (B ⥤ Y)` is a folk fibration. -/
theorem pullbackCotensorMap_isFibration {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y)
    (hI : cofibrations FolkCat.{u} I) (hP : fibrations FolkCat.{u} P) :
    fibrations FolkCat.{u} (pullbackCotensorMap I P) := by
  intro F target e
  let eFst : (I ⋙ F) ≅ target.fst :=
    ⟨e.hom.fst, e.inv.fst, congrArg FunctorPullbackHom.fst e.hom_inv_id,
      congrArg FunctorPullbackHom.fst e.inv_hom_id⟩
  let eSnd : (F ⋙ P) ≅ target.snd :=
    ⟨e.hom.snd, e.inv.snd, congrArg FunctorPullbackHom.snd e.hom_inv_id,
      congrArg FunctorPullbackHom.snd e.inv_hom_id⟩
  have choiceAt (b : B.Carrier) :
      ∃ (x : X.Carrier) (hx : P.obj x = target.snd.obj b) (ψ : F.obj b ≅ x),
        P.mapIso ψ ≪≫ eqToIso hx = eSnd.app b ∧
        ∀ (a : A.Carrier) (ha : I.obj a = b),
          ∃ hfa : x = target.fst.obj a,
            ψ = eqToIso (congrArg F.obj ha.symm) ≪≫ eFst.app a ≪≫ eqToIso hfa.symm := by
    open Classical in
    by_cases h : ∃ a : A.Carrier, I.obj a = b
    · have onImg : ∀ (a₀ : A.Carrier) (b₀ : B.Carrier), I.obj a₀ = b₀ →
          ∃ (x : X.Carrier) (hx : P.obj x = target.snd.obj b₀) (ψ : F.obj b₀ ≅ x),
            P.mapIso ψ ≪≫ eqToIso hx = eSnd.app b₀ ∧
            ∀ (a : A.Carrier) (ha : I.obj a = b₀),
              ∃ hfa : x = target.fst.obj a,
                ψ = eqToIso (congrArg F.obj ha.symm) ≪≫ eFst.app a ≪≫ eqToIso hfa.symm := by
        rintro a₀ _ rfl
        refine ⟨target.fst.obj a₀, Functor.congr_obj target.comm a₀, eFst.app a₀, Iso.ext ?_,
          fun a ha ↦ ?_⟩
        · have hc := e.hom.comm a₀
          change P.map (e.hom.fst.app a₀) ≫ eqToHom (Functor.congr_obj target.comm a₀) =
            e.hom.snd.app (I.obj a₀)
          exact hc.trans (Category.id_comp _)
        · have ea : a = a₀ := hI ha
          subst ea
          exact ⟨rfl, Iso.ext (by simp)⟩
      exact onImg h.choose b h.choose_spec
    · obtain ⟨x, hx, ψ, hψ⟩ := hP (eSnd.app b)
      exact ⟨x, hx, ψ, hψ, fun a ha ↦ False.elim (h ⟨a, ha⟩)⟩
  let gObj (b : B.Carrier) : X.Carrier := (choiceAt b).choose
  let hq (b : B.Carrier) : P.obj (gObj b) = target.snd.obj b := (choiceAt b).choose_spec.choose
  let ψ (b : B.Carrier) : F.obj b ≅ gObj b := (choiceAt b).choose_spec.choose_spec.choose
  have hψP (b : B.Carrier) : P.mapIso (ψ b) ≪≫ eqToIso (hq b) = eSnd.app b :=
    (choiceAt b).choose_spec.choose_spec.choose_spec.1
  have hψI (a : A.Carrier) :
      ∃ hfa : gObj (I.obj a) = target.fst.obj a,
        ψ (I.obj a) = eFst.app a ≪≫ eqToIso hfa.symm := by
    obtain ⟨hfa, hIso⟩ := (choiceAt (I.obj a)).choose_spec.choose_spec.choose_spec.2 a rfl
    exact ⟨hfa, by simpa using hIso⟩
  let G : B.Carrier ⥤ X.Carrier :=
    { obj := gObj
      map {b₁ b₂} f := (ψ b₁).inv ≫ F.map f ≫ (ψ b₂).hom
      map_id _ := by simp
      map_comp _ _ := by simp }
  let η : F ≅ G := NatIso.ofComponents ψ (fun f ↦ by dsimp [G]; simp)
  have hIG : I ⋙ G = target.fst := by
    refine CategoryTheory.Functor.ext (fun a ↦ (hψI a).choose) (fun a₁ a₂ f ↦ ?_)
    have h₁ : (ψ (I.obj a₁)).inv = eqToHom (hψI a₁).choose ≫ e.inv.fst.app a₁ :=
      congrArg Iso.inv (hψI a₁).choose_spec
    have h₂ : (ψ (I.obj a₂)).hom = e.hom.fst.app a₂ ≫ eqToHom (hψI a₂).choose.symm :=
      congrArg Iso.hom (hψI a₂).choose_spec
    change (ψ (I.obj a₁)).inv ≫ F.map (I.map f) ≫ (ψ (I.obj a₂)).hom =
      eqToHom (hψI a₁).choose ≫ target.fst.map f ≫ eqToHom (hψI a₂).choose.symm
    rw [h₁, h₂]
    have hnat : F.map (I.map f) ≫ e.hom.fst.app a₂ = e.hom.fst.app a₁ ≫ target.fst.map f :=
      e.hom.fst.naturality f
    have hinv : e.inv.fst.app a₁ ≫ e.hom.fst.app a₁ = 𝟙 (target.fst.obj a₁) :=
      congrArg (fun t : target.fst ⟶ target.fst ↦ t.app a₁)
        (congrArg FunctorPullbackHom.fst e.inv_hom_id)
    have hnat' : e.inv.fst.app a₁ ≫ F.map (I.map f) ≫ e.hom.fst.app a₂ = target.fst.map f := by
      rw [hnat, ← Category.assoc, hinv, Category.id_comp]
    have hlhs : (eqToHom (hψI a₁).choose ≫ e.inv.fst.app a₁) ≫ F.map (I.map f) ≫
          (e.hom.fst.app a₂ ≫ eqToHom (hψI a₂).choose.symm) =
        eqToHom (hψI a₁).choose ≫ (e.inv.fst.app a₁ ≫ F.map (I.map f) ≫ e.hom.fst.app a₂) ≫
          eqToHom (hψI a₂).choose.symm := by
      simp only [Category.assoc]
    rw [hlhs, hnat']
  have hGP : G ⋙ P = target.snd := by
    refine CategoryTheory.Functor.ext hq (fun b₁ b₂ f ↦ ?_)
    have hP_hom (b : B.Carrier) :
        P.map (ψ b).hom = e.hom.snd.app b ≫ eqToHom (hq b).symm := by
      have h : P.map (ψ b).hom ≫ eqToHom (hq b) = e.hom.snd.app b := congrArg Iso.hom (hψP b)
      have t := h =≫ eqToHom (hq b).symm
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at t
      exact t
    have hP_inv (b : B.Carrier) :
        P.map (ψ b).inv = eqToHom (hq b) ≫ e.inv.snd.app b := by
      have h : eqToHom (hq b).symm ≫ P.map (ψ b).inv = e.inv.snd.app b := congrArg Iso.inv (hψP b)
      have t := eqToHom (hq b) ≫= h
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at t
      exact t
    have hnat : P.map (F.map f) ≫ e.hom.snd.app b₂ = e.hom.snd.app b₁ ≫ target.snd.map f :=
      e.hom.snd.naturality f
    have hinv : e.inv.snd.app b₁ ≫ e.hom.snd.app b₁ = 𝟙 (target.snd.obj b₁) :=
      congrArg (fun t : target.snd ⟶ target.snd ↦ t.app b₁)
        (congrArg FunctorPullbackHom.snd e.inv_hom_id)
    change P.map ((ψ b₁).inv ≫ F.map f ≫ (ψ b₂).hom) =
      eqToHom (hq b₁) ≫ target.snd.map f ≫ eqToHom (hq b₂).symm
    rw [Functor.map_comp, Functor.map_comp, hP_inv b₁, hP_hom b₂]
    have hnat' : e.inv.snd.app b₁ ≫ P.map (F.map f) ≫ e.hom.snd.app b₂ = target.snd.map f := by
      rw [hnat, ← Category.assoc, hinv, Category.id_comp]
    have hlhs : (eqToHom (hq b₁) ≫ e.inv.snd.app b₁) ≫ P.map (F.map f) ≫
          (e.hom.snd.app b₂ ≫ eqToHom (hq b₂).symm) =
        eqToHom (hq b₁) ≫ (e.inv.snd.app b₁ ≫ P.map (F.map f) ≫ e.hom.snd.app b₂) ≫
          eqToHom (hq b₂).symm := by
      simp only [Category.assoc]
    rw [hlhs, hnat']
  have hTarget : (pullbackCotensorMap I P).obj G = target := by
    have mkEq : ∀ (u v : FunctorPullback I P), u.fst = v.fst → u.snd = v.snd → u = v := by
      rintro ⟨f₁, s₁, c₁⟩ ⟨f₂, s₂, c₂⟩ rfl rfl; rfl
    exact mkEq _ _ hIG hGP
  refine ⟨G, hTarget, η, Iso.ext ?_⟩
  have eqToHom_fst : ∀ {u v : FunctorPullback I P} (h : u = v),
      (eqToHom h).fst = eqToHom (congrArg FunctorPullback.fst h) := by
    rintro u _ rfl; rfl
  have eqToHom_snd : ∀ {u v : FunctorPullback I P} (h : u = v),
      (eqToHom h).snd = eqToHom (congrArg FunctorPullback.snd h) := by
    rintro u _ rfl; rfl
  apply FunctorPullbackHom.ext
  · change Functor.whiskerLeft I η.hom ≫ (eqToHom hTarget).fst = e.hom.fst
    rw [eqToHom_fst hTarget]
    apply NatTrans.ext
    funext a
    rw [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app]
    change (ψ (I.obj a)).hom ≫ eqToHom (Functor.congr_obj (congrArg FunctorPullback.fst hTarget) a) =
      e.hom.fst.app a
    have h₁ : (ψ (I.obj a)).hom = e.hom.fst.app a ≫ eqToHom (hψI a).choose.symm :=
      congrArg Iso.hom (hψI a).choose_spec
    rw [h₁, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · change Functor.whiskerRight η.hom P ≫ (eqToHom hTarget).snd = e.hom.snd
    rw [eqToHom_snd hTarget]
    apply NatTrans.ext
    funext b
    rw [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app]
    change P.map (ψ b).hom ≫ eqToHom (Functor.congr_obj (congrArg FunctorPullback.snd hTarget) b) =
      e.hom.snd.app b
    exact congrArg Iso.hom (hψP b)

/-- SM7 (trivial-fibration target clause): if `I : A ⟶ B` is a folk cofibration and
`P : X ⟶ Y` is a folk trivial fibration, then `pullbackCotensorMap I P` is a trivial fibration. -/
theorem pullbackCotensorMap_trivialFibration_of_trivFib {A B X Y : FolkCat.{u}}
    (I : A ⟶ B) (P : X ⟶ Y) (hI : cofibrations FolkCat.{u} I)
    (hP : trivialFibrations FolkCat.{u} P) :
    trivialFibrations FolkCat.{u} (pullbackCotensorMap I P) := by
  rw [folkTrivialFibration_iff]
  obtain ⟨_, ⟨ffP⟩⟩ := (folkTrivialFibration_iff P).mp hP
  have : P.Full := ffP.full
  have : P.Faithful := ffP.faithful
  refine ⟨fun u ↦ ?_, ⟨?_⟩⟩
  · have hlift := folk_lifting_cof_trivFib I P hI hP
    have sq : CommSq u.fst I P u.snd := ⟨u.comm⟩
    have : sq.HasLift := hlift.sq_hasLift sq
    refine ⟨sq.lift, ?_⟩
    cases u
    dsimp [pullbackCotensorMap] at *
    have h1 : I ⋙ sq.lift = _ := sq.fac_left
    have h2 : sq.lift ⋙ P = _ := sq.fac_right
    congr 1
  · refine
      { preimage {F G} α :=
          { app b := ffP.preimage (α.snd.app b)
            naturality b₁ b₂ f := P.map_injective (by
              have h1 : P.map (F.map f ≫ ffP.preimage (α.snd.app b₂)) =
                  P.map (F.map f) ≫ α.snd.app b₂ := by
                rw [P.map_comp, ffP.map_preimage]
              have h2 : P.map (ffP.preimage (α.snd.app b₁) ≫ G.map f) =
                  α.snd.app b₁ ≫ P.map (G.map f) := by
                rw [P.map_comp, ffP.map_preimage]
              exact h1.trans ((α.snd.naturality f).trans h2.symm)) }
        map_preimage {F G} α := by
          apply FunctorPullbackHom.ext
          · apply NatTrans.ext
            funext a
            apply P.map_injective
            have hc : P.map (α.fst.app a) = α.snd.app (I.obj a) := by
              have t := α.comm a
              exact (Category.comp_id _).symm.trans (t.trans (Category.id_comp _))
            exact (ffP.map_preimage (α.snd.app (I.obj a))).trans hc.symm
          · apply NatTrans.ext
            funext b
            exact ffP.map_preimage (α.snd.app b)
        preimage_map {F G} η := by
          apply NatTrans.ext
          funext b
          exact ffP.preimage_map (η.app b) }

/-- SM7 (trivial-cofibration source clause): if `I : A ⟶ B` is a folk trivial cofibration and
`P : X ⟶ Y` is a folk fibration, then `pullbackCotensorMap I P` is a trivial fibration. -/
theorem pullbackCotensorMap_trivialFibration_of_trivCof {A B X Y : FolkCat.{u}}
    (I : A ⟶ B) (P : X ⟶ Y) (hI : trivialCofibrations FolkCat.{u} I)
    (hP : fibrations FolkCat.{u} P) :
    trivialFibrations FolkCat.{u} (pullbackCotensorMap I P) := by
  rw [folkTrivialFibration_iff]
  have : I.IsEquivalence := (weakEquivalence_iff I).mp ((mem_trivialCofibrations_iff I).mp hI).2
  let E : A.Carrier ≌ B.Carrier := I.asEquivalence
  refine ⟨fun u ↦ ?_, ⟨?_⟩⟩
  · have hlift := folk_lifting_trivCof_fib I P hI hP
    have sq : CommSq u.fst I P u.snd := ⟨u.comm⟩
    have : sq.HasLift := hlift.sq_hasLift sq
    refine ⟨sq.lift, ?_⟩
    cases u
    dsimp [pullbackCotensorMap] at *
    have h1 : I ⋙ sq.lift = _ := sq.fac_left
    have h2 : sq.lift ⋙ P = _ := sq.fac_right
    congr 1
  · refine
      { preimage {F G} α :=
          { app b :=
              F.map (E.counitIso.inv.app b) ≫ α.fst.app (E.inverse.obj b) ≫
                G.map (E.counitIso.hom.app b)
            naturality b₁ b₂ f := by
              have hnat₁ : f ≫ E.counitIso.inv.app b₂ =
                  E.counitIso.inv.app b₁ ≫ I.map (E.inverse.map f) :=
                E.counitIso.inv.naturality f
              have hnat₂ : I.map (E.inverse.map f) ≫ E.counitIso.hom.app b₂ =
                  E.counitIso.hom.app b₁ ≫ f :=
                E.counitIso.hom.naturality f
              have hα : F.map (I.map (E.inverse.map f)) ≫ α.fst.app (E.inverse.obj b₂) =
                  α.fst.app (E.inverse.obj b₁) ≫ G.map (I.map (E.inverse.map f)) :=
                α.fst.naturality (E.inverse.map f)
              have step1 : F.map f ≫ F.map (E.counitIso.inv.app b₂) =
                  F.map (E.counitIso.inv.app b₁) ≫ F.map (I.map (E.inverse.map f)) := by
                rw [← F.map_comp, hnat₁, F.map_comp]
              have step2 : G.map (I.map (E.inverse.map f)) ≫ G.map (E.counitIso.hom.app b₂) =
                  G.map (E.counitIso.hom.app b₁) ≫ G.map f := by
                rw [← G.map_comp, hnat₂, G.map_comp]
              calc
                F.map f ≫ F.map (E.counitIso.inv.app b₂) ≫ α.fst.app (E.inverse.obj b₂) ≫
                    G.map (E.counitIso.hom.app b₂)
                  = (F.map f ≫ F.map (E.counitIso.inv.app b₂)) ≫ α.fst.app (E.inverse.obj b₂) ≫
                      G.map (E.counitIso.hom.app b₂) := by simp only [Category.assoc]
                _ = F.map (E.counitIso.inv.app b₁) ≫
                      (F.map (I.map (E.inverse.map f)) ≫ α.fst.app (E.inverse.obj b₂)) ≫
                      G.map (E.counitIso.hom.app b₂) := by rw [step1]; simp only [Category.assoc]
                _ = F.map (E.counitIso.inv.app b₁) ≫ α.fst.app (E.inverse.obj b₁) ≫
                      (G.map (I.map (E.inverse.map f)) ≫ G.map (E.counitIso.hom.app b₂)) := by
                        rw [hα]; simp only [Category.assoc]
                _ = (F.map (E.counitIso.inv.app b₁) ≫ α.fst.app (E.inverse.obj b₁) ≫
                      G.map (E.counitIso.hom.app b₁)) ≫ G.map f := by
                        rw [step2]; simp only [Category.assoc] }
        map_preimage {F G} α := by
          apply FunctorPullbackHom.ext
          · apply NatTrans.ext
            funext a
            have htri₁ : E.counitIso.hom.app (I.obj a) = I.map (E.unitIso.inv.app a) := by
              have t : I.map (E.unitIso.inv.app a) ≫ I.map (E.unitIso.hom.app a) ≫
                  E.counitIso.hom.app (I.obj a) = I.map (E.unitIso.inv.app a) ≫ 𝟙 (I.obj a) :=
                I.map (E.unitIso.inv.app a) ≫= E.functor_unitIso_comp a
              simpa [← Category.assoc, ← I.map_comp] using t
            have htri₂ : E.counitIso.inv.app (I.obj a) = I.map (E.unitIso.hom.app a) := by
              have t : (I.map (E.unitIso.hom.app a) ≫ E.counitIso.hom.app (I.obj a)) ≫
                  E.counitIso.inv.app (I.obj a) = 𝟙 (I.obj a) ≫ E.counitIso.inv.app (I.obj a) :=
                E.functor_unitIso_comp a =≫ E.counitIso.inv.app (I.obj a)
              rw [Category.assoc, Iso.hom_inv_id_app] at t
              exact (Category.id_comp _).symm.trans (t.symm.trans (Category.comp_id _))
            have hα : F.map (I.map (E.unitIso.hom.app a)) ≫ α.fst.app (E.inverse.obj (I.obj a)) =
                α.fst.app a ≫ G.map (I.map (E.unitIso.hom.app a)) :=
              α.fst.naturality (E.unitIso.hom.app a)
            have hGid : G.map (I.map (E.unitIso.hom.app a)) ≫
                G.map (I.map (E.unitIso.inv.app a)) = 𝟙 (G.obj (I.obj a)) := by
              rw [← G.map_comp, ← I.map_comp, Iso.hom_inv_id_app, I.map_id, G.map_id]
              rfl
            change F.map (E.counitIso.inv.app (I.obj a)) ≫ α.fst.app (E.inverse.obj (I.obj a)) ≫
              G.map (E.counitIso.hom.app (I.obj a)) = α.fst.app a
            rw [htri₁, htri₂, ← Category.assoc, hα, Category.assoc, hGid]
            exact Category.comp_id _
          · apply NatTrans.ext
            funext b
            have hc : P.map (α.fst.app (E.inverse.obj b)) = α.snd.app (I.obj (E.inverse.obj b)) := by
              have t := α.comm (E.inverse.obj b)
              exact (Category.comp_id _).symm.trans (t.trans (Category.id_comp _))
            have hnat : P.map (F.map (E.counitIso.inv.app b)) ≫ α.snd.app (I.obj (E.inverse.obj b)) =
                α.snd.app b ≫ P.map (G.map (E.counitIso.inv.app b)) :=
              α.snd.naturality (E.counitIso.inv.app b)
            have hPid : P.map (G.map (E.counitIso.inv.app b)) ≫
                P.map (G.map (E.counitIso.hom.app b)) = 𝟙 (P.obj (G.obj b)) := by
              rw [← P.map_comp, ← G.map_comp, Iso.inv_hom_id_app, G.map_id, P.map_id]
              rfl
            change P.map (F.map (E.counitIso.inv.app b) ≫ α.fst.app (E.inverse.obj b) ≫
              G.map (E.counitIso.hom.app b)) = α.snd.app b
            rw [P.map_comp, P.map_comp, hc, ← Category.assoc, hnat, Category.assoc, hPid]
            exact Category.comp_id _
        preimage_map {F G} η := by
          apply NatTrans.ext
          funext b
          have hnat : F.map (E.counitIso.inv.app b) ≫ η.app (I.obj (E.inverse.obj b)) =
              η.app b ≫ G.map (E.counitIso.inv.app b) :=
            η.naturality (E.counitIso.inv.app b)
          change F.map (E.counitIso.inv.app b) ≫ η.app (I.obj (E.inverse.obj b)) ≫
            G.map (E.counitIso.hom.app b) = η.app b
          rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp]
          simp }

/-- A monomorphism of simplicial sets induces a folk cofibration (injective on objects) on
fundamental groupoids. -/
theorem mapFundamentalGroupoid_cofibration {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    cofibrations FolkCat.{u}
      (show FolkCat.of K.FundamentalGroupoid ⟶ FolkCat.of L.FundamentalGroupoid from
        SSet.mapFundamentalGroupoid j) := by
  intro x y h
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  have hmono : Mono (j.app (op ⦋0⦌)) := inferInstance
  have hinj : Function.Injective (j.app (op ⦋0⦌)) := (mono_iff_injective _).mp hmono
  have hpt : j.app (op ⦋0⦌) x = j.app (op ⦋0⦌) y :=
    congrArg SSet.Truncated.FundamentalGroupoid.pt h
  exact congrArg SSet.FundamentalGroupoid.mk (hinj hpt)

end PullbackCotensor

/-! ### `BC₂` strict diagrams and identification of our `#3400` chunk factorizations -/

/-- The single-object groupoid `BC₂` in universe `u`, with `Bool` XOR composition. -/
abbrev BC₂ : Type u := PUnit.{u + 1}

instance bc₂Groupoid : Groupoid.{u} BC₂.{u} where
  Hom _ _ := ULift.{u} Bool
  id _ := ⟨false⟩
  comp a b := ⟨xor a.down b.down⟩
  inv a := a
  id_comp a := ULift.ext (Bool.false_xor a.down)
  comp_id a := ULift.ext (Bool.xor_false a.down)
  assoc a b c := ULift.ext (Bool.xor_assoc a.down b.down c.down)
  inv_comp a := ULift.ext (Bool.xor_self a.down)
  comp_inv a := ULift.ext (Bool.xor_self a.down)

/-- A small category equipped with a strict `C₂` involution `A ⋙ A = 𝟭 X`. -/
structure StrictC₂Cat where
  X : FolkCat.{u}
  A : X.Carrier ⥤ X.Carrier
  aa : A ⋙ A = 𝟭 X.Carrier

/-- Strict functors `BC₂ ⥤ FolkCat` biject with categories carrying a strict `C₂` action. -/
def bc₂DiagramEquiv : (BC₂.{u} ⥤ FolkCat.{u}) ≃ StrictC₂Cat.{u} where
  toFun D :=
    { X := D.obj PUnit.unit
      A := D.map (⟨true⟩ : (PUnit.unit : BC₂.{u}) ⟶ PUnit.unit)
      aa := by
        change D.map ⟨true⟩ ≫ D.map ⟨true⟩ = 𝟙 (D.obj PUnit.unit)
        rw [← D.map_comp, ← D.map_id]
        rfl }
  invFun S :=
    { obj _ := S.X
      map g := if g.down then S.A else 𝟙 S.X
      map_id _ := rfl
      map_comp a b := by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · rfl
        · rfl
        · exact S.aa.symm }
  left_inv D := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y g ↦ ?_)
    rcases x with ⟨⟩
    rcases y with ⟨⟩
    rcases g with ⟨_ | _⟩
    · change 𝟙 (D.obj PUnit.unit) = 𝟙 _ ≫ D.map (𝟙 PUnit.unit) ≫ 𝟙 _
      rw [D.map_id]
      rfl
    · simp
  right_inv S := by
    cases S
    rfl

/-- Projective weak equivalences on `BC₂ ⥤ FolkCat`: natural transformations whose single
component is a categorical equivalence. -/
def bc₂ProjectiveWeakEquivalences : MorphismProperty (BC₂.{u} ⥤ FolkCat.{u}) :=
  fun _ _ η ↦ weakEquivalences FolkCat.{u} (η.app PUnit.unit)

/-- Projective fibrations on `BC₂ ⥤ FolkCat`: natural transformations whose single component is
an isofibration. -/
def bc₂ProjectiveFibrations : MorphismProperty (BC₂.{u} ⥤ FolkCat.{u}) :=
  fun _ _ η ↦ fibrations FolkCat.{u} (η.app PUnit.unit)

/-- Projective trivial fibrations on `BC₂ ⥤ FolkCat`: natural transformations whose single
component is surjective on objects and fully faithful. -/
def bc₂ProjectiveTrivialFibrations : MorphismProperty (BC₂.{u} ⥤ FolkCat.{u}) :=
  bc₂ProjectiveFibrations ⊓ bc₂ProjectiveWeakEquivalences

/-- Build a natural transformation in `BC₂ ⥤ FolkCat` from an equivariant functor. -/
def bc₂NatTrans {S T : StrictC₂Cat.{u}} (F : S.X.Carrier ⥤ T.X.Carrier)
    (hcomm : S.A ⋙ F = F ⋙ T.A) :
    bc₂DiagramEquiv.symm S ⟶ bc₂DiagramEquiv.symm T where
  app _ := F
  naturality _ _ g := by
    rcases g with ⟨_ | _⟩
    · rfl
    · exact hcomm

/-- Our incoming padded fan factorization (`StrictChunkIncomingFan`) factors the coproduct map into
a projective cofibration (lifting against every projective trivial fibration in `BC₂ ⥤ FolkCat`)
followed by a projective trivial fibration, with mapping-groupoid nerve landing in Rezk's
simplicial hom `(Z₁ ⟶[SSet] Z₂)`. -/
theorem incomingFan_in_folkModelClasses {I : Type u} (d e : Incoming.Fan.{u} I) (R : Arities.{u}) :
    let Z₁ : FolkCat.{u} := FolkCat.of (d.input.Z R)
    let Z₂ : FolkCat.{u} := FolkCat.of (e.input.Z R)
    let DSum : StrictC₂Cat.{u} := ⟨FolkCat.of d.SumX, d.input.A, d.input.aa⟩
    let DZ : StrictC₂Cat.{u} := ⟨Z₁, Incoming.rotate d.input.data, Incoming.rotate_sq d.input.data⟩
    let DY : StrictC₂Cat.{u} := ⟨FolkCat.of d.Y, d.B, d.bb⟩
    let inclF : FolkCat.of d.SumX ⟶ Z₁ := d.input.incl R
    let projF : Z₁ ⟶ FolkCat.of d.Y := d.input.proj R
    let inclNT : bc₂DiagramEquiv.symm DSum ⟶ bc₂DiagramEquiv.symm DZ :=
      bc₂NatTrans inclF
        (Incoming.inclusion_equivariant d.input.data d.hc d.input.F (fun _ ↦ rfl) d.input.A
          (fun _ ↦ rfl))
    let projNT : bc₂DiagramEquiv.symm DZ ⟶ bc₂DiagramEquiv.symm DY :=
      bc₂NatTrans projF (d.actions R).2.2
    cofibrations FolkCat.{u} inclF ∧
    trivialFibrations FolkCat.{u} projF ∧
    bc₂ProjectiveTrivialFibrations projNT ∧
    (∀ {K L : BC₂.{u} ⥤ FolkCat.{u}} (Q : K ⟶ L),
      bc₂ProjectiveTrivialFibrations Q → HasLiftingProperty inclNT Q) ∧
    ∃ m : nerve (Incoming.Fan.Maps d e) ⟶ (Z₁ ⟶[SSet.{u}] Z₂),
      m = Incoming.Fan.onNerve d e R := by
  obtain ⟨_, hinj, hsurj, hff⟩ := d.factors R
  let Z₁ : FolkCat.{u} := FolkCat.of (d.input.Z R)
  let projF : Z₁ ⟶ FolkCat.of d.Y := d.input.proj R
  have hProjTriv : trivialFibrations FolkCat.{u} projF :=
    (folkTrivialFibration_iff projF).mpr ⟨hsurj, hff⟩
  refine ⟨hinj, hProjTriv,
    ⟨(fibration_iff projF).mp ((mem_trivialFibrations_iff projF).mp hProjTriv).1,
      (weakEquivalence_iff projF).mp ((mem_trivialFibrations_iff projF).mp hProjTriv).2⟩, ?_,
    Incoming.Fan.onNerve d e R, rfl⟩
  intro K L Q hQ
  obtain ⟨hQsurj, ⟨hQff⟩⟩ := (folkTrivialFibration_iff (Q.app PUnit.unit)).mp
    ((mem_trivialFibrations_iff (Q.app PUnit.unit)).mpr
      ⟨(fibration_iff (Q.app PUnit.unit)).mpr hQ.1,
        (weakEquivalence_iff (Q.app PUnit.unit)).mpr hQ.2⟩)
  let QF : (K.obj PUnit.unit).Carrier ⥤ (L.obj PUnit.unit).Carrier := Q.app PUnit.unit
  let : QF.Full := hQff.full
  let : QF.Faithful := hQff.faithful
  let KS := bc₂DiagramEquiv K
  let LS := bc₂DiagramEquiv L
  have hQcomm : KS.A ⋙ QF = QF ⋙ LS.A :=
    Q.naturality (⟨true⟩ : (PUnit.unit : BC₂.{u}) ⟶ PUnit.unit)
  refine ⟨fun {U V} sq ↦ ?_⟩
  have hUcomm : d.input.A ⋙ U.app PUnit.unit = U.app PUnit.unit ⋙ KS.A :=
    U.naturality (⟨true⟩ : (PUnit.unit : BC₂.{u}) ⟶ PUnit.unit)
  have hVcomm : Incoming.rotate d.input.data ⋙ V.app PUnit.unit = V.app PUnit.unit ⋙ LS.A :=
    V.naturality (⟨true⟩ : (PUnit.unit : BC₂.{u}) ⟶ PUnit.unit)
  have hsq : U.app PUnit.unit ⋙ QF = d.input.incl R ⋙ V.app PUnit.unit :=
    congrArg (fun η : _ ⟶ L ↦ η.app PUnit.unit) sq.w
  obtain ⟨H, hHI, hHQ, hHcomm⟩ :=
    Incoming.projective_lift d.input.data d.hc d.input.F (fun _ ↦ rfl) d.input.A
      (fun _ ↦ rfl) KS.A KS.aa LS.A QF hQsurj hQcomm
      (U.app PUnit.unit) (V.app PUnit.unit) hUcomm hVcomm hsq
  let Hnt : bc₂DiagramEquiv.symm ⟨FolkCat.of (d.input.Z R), Incoming.rotate d.input.data,
      Incoming.rotate_sq d.input.data⟩ ⟶ K :=
    { app _ := H
      naturality x y g := by
        rcases x with ⟨⟩; rcases y with ⟨⟩; rcases g with ⟨_ | _⟩
        · change (𝟭 (d.input.Z R)) ⋙ H = H ⋙ K.map (𝟙 PUnit.unit)
          rw [K.map_id]; rfl
        · exact hHcomm }
  refine ⟨⟨Hnt, ?_, ?_⟩⟩
  · ext x; rcases x with ⟨⟩; exact hHI
  · ext x; rcases x with ⟨⟩; exact hHQ

/-- Our outgoing padded fan factorization (`StrictChunkOutgoingFan`) factors the product map into
a projective trivial cofibration (lifting against every projective fibration in `BC₂ ⥤ FolkCat`)
followed by a projective fibration, with mapping-groupoid nerve landing in Rezk's simplicial hom
`(Z₁ ⟶[SSet] Z₂)`. -/
theorem outgoingFan_in_folkModelClasses {I : Type u} (d e : Outgoing.Fan.{u} I) (R : Arities.{u}) :
    let Z₁ : FolkCat.{u} := FolkCat.of (d.output.Z R)
    let Z₂ : FolkCat.{u} := FolkCat.of (e.output.Z R)
    let DX : StrictC₂Cat.{u} := ⟨FolkCat.of d.X, d.A, d.aa⟩
    let DZ : StrictC₂Cat.{u} := ⟨Z₁, d.output.rotate R, d.output.rotate_sq R⟩
    let DProd : StrictC₂Cat.{u} := ⟨FolkCat.of d.ProdY, d.output.B, d.output.bb⟩
    let inclF : FolkCat.of d.X ⟶ Z₁ := d.output.incl R
    let projF : Z₁ ⟶ FolkCat.of d.ProdY := d.output.proj R
    let inclNT : bc₂DiagramEquiv.symm DX ⟶ bc₂DiagramEquiv.symm DZ :=
      bc₂NatTrans inclF (d.actions R).2.1
    let projNT : bc₂DiagramEquiv.symm DZ ⟶ bc₂DiagramEquiv.symm DProd :=
      bc₂NatTrans projF (d.actions R).2.2.2
    trivialCofibrations FolkCat.{u} inclF ∧
    fibrations FolkCat.{u} projF ∧
    bc₂ProjectiveFibrations projNT ∧
    (∀ {K L : BC₂.{u} ⥤ FolkCat.{u}} (Q : K ⟶ L),
      bc₂ProjectiveFibrations Q → HasLiftingProperty inclNT Q) ∧
    ∃ m : nerve (Outgoing.Fan.Maps d e) ⟶ (Z₁ ⟶[SSet.{u}] Z₂),
      m = Outgoing.Fan.onNerve d e R := by
  obtain ⟨_, hinj, ⟨heq⟩, hfib⟩ := d.factors R
  let Z₁ : FolkCat.{u} := FolkCat.of (d.output.Z R)
  let inclF : FolkCat.of d.X ⟶ Z₁ := d.output.incl R
  have hInclTriv : trivialCofibrations FolkCat.{u} inclF :=
    (mem_trivialCofibrations_iff inclF).mpr
      ⟨(cofibration_iff inclF).mpr hinj, (weakEquivalence_iff inclF).mpr heq⟩
  refine ⟨hInclTriv, hfib, hfib, ?_,
    Outgoing.Fan.onNerve d e R, rfl⟩
  intro K L Q hQ
  let KS := bc₂DiagramEquiv K
  let LS := bc₂DiagramEquiv L
  have hQcomm : KS.A ⋙ Q.app PUnit.unit = Q.app PUnit.unit ⋙ LS.A :=
    Q.naturality (⟨true⟩ : (PUnit.unit : BC₂.{u}) ⟶ PUnit.unit)
  refine ⟨fun {U V} sq ↦ ?_⟩
  have hUcomm : d.A ⋙ U.app PUnit.unit = U.app PUnit.unit ⋙ KS.A :=
    U.naturality (⟨true⟩ : (PUnit.unit : BC₂.{u}) ⟶ PUnit.unit)
  have hVcomm : d.output.rotate R ⋙ V.app PUnit.unit = V.app PUnit.unit ⋙ LS.A :=
    V.naturality (⟨true⟩ : (PUnit.unit : BC₂.{u}) ⟶ PUnit.unit)
  have hsq : U.app PUnit.unit ⋙ Q.app PUnit.unit = d.output.incl R ⋙ V.app PUnit.unit :=
    congrArg (fun η : _ ⟶ L ↦ η.app PUnit.unit) sq.w
  obtain ⟨H, hHI, hHQ, hHcomm⟩ :=
    d.output.projective_lift R KS.A KS.aa LS.A (Q.app PUnit.unit) hQ hQcomm
      (U.app PUnit.unit) (V.app PUnit.unit) hUcomm hVcomm hsq
  let Hnt : bc₂DiagramEquiv.symm ⟨FolkCat.of (d.output.Z R), d.output.rotate R,
      d.output.rotate_sq R⟩ ⟶ K :=
    { app _ := H
      naturality x y g := by
        rcases x with ⟨⟩; rcases y with ⟨⟩; rcases g with ⟨_ | _⟩
        · change (𝟭 (d.output.Z R)) ⋙ H = H ⋙ K.map (𝟙 PUnit.unit)
          rw [K.map_id]; rfl
        · exact hHcomm }
  refine ⟨⟨Hnt, ?_, ?_⟩⟩
  · ext x; rcases x with ⟨⟩; exact hHI
  · ext x; rcases x with ⟨⟩; exact hHQ

section Moving

open W

/-- Moving witness in `FolkCat.{0}`: `(W, moving)` corresponds to a nontrivial strict `BC₂` diagram,
every object is bifibrant, and the natural isomorphism `moving ≅ 𝟭 W` furnishes a moving 1-simplex
in Rezk's simplicial hom `(FolkCat.of W ⟶[SSet.{0}] FolkCat.of W)` with distinct endpoints. -/
example :
    let WCat : FolkCat.{0} := FolkCat.of W
    let D : BC₂.{0} ⥤ FolkCat.{0} := bc₂DiagramEquiv.symm ⟨WCat, moving, moving_sq⟩
    let edge : (WCat ⟶[SSet.{0}] WCat) _⦋1⦌ :=
      ComposableArrows.mk₁ (C := Core (W ⥤ W))
        (X₀ := (⟨moving⟩ : Core (W ⥤ W))) (X₁ := ⟨𝟭 W⟩)
        ⟨comparison (fun x ↦ ⟨component_move x⟩)⟩
    IsCofibrant WCat ∧ IsFibrant WCat ∧
    (D.map (X := PUnit.unit) (Y := PUnit.unit) ⟨true⟩).obj (W.pair false) = W.pair true ∧
    (edge : ComposableArrows (Core (W ⥤ W)) 1).left.of.obj (W.pair false) = W.pair true ∧
    (edge : ComposableArrows (Core (W ⥤ W)) 1).right.of.obj (W.pair false) = W.pair false :=
  ⟨folk_isCofibrant _, folk_isFibrant _, rfl, rfl, rfl⟩

end Moving

end HigherToposTheory.Examples.UnequalComponents.Padding.FolkModel
