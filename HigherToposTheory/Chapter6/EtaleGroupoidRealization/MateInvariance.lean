module

public import HigherToposTheory.Chapter7.LeftAdjointableSquares
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# Invariance of Left Adjointable Squares under Target Equivalences and Leg Conjugation

Supporting invariance results for HTT Theorem 6.3.5.13 step `(b″)` (April 2017, printed
pp. 623–626, terminal shift convention following Keima Akasaka (`@Yonoha`), Hub #4060
comment 8021263839).

Proves that `IsLeftAdjointable` (HTT Definition 7.3.1.1) and `IsLeftAdjointableSquare`
(HTT Definition 7.3.1.2) are invariant under:
1. postcomposing the common target by an equivalence of categories (resp. a categorical
   equivalence of quasicategories),
2. conjugating both target legs (and more generally all four legs) by natural isomorphisms,
3. while retaining explicit equality of the pasted commutativity witnesses.

This transports `StrictMate` on the strict slice pushout model of Remark 6.3.5.8 to an
actual pushout square in `LTop` compared along a categorical equivalence of targets,
for `ShiftChange.EtaleShiftComparison` and `ShiftMateClient.coequalizerOfShiftMate`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.ShiftSection

noncomputable section

/-! ### Section 1: Ordinary categories (`IsLeftAdjointable`) -/

section OrdinaryInvariance

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C' : Type u₁} [Category.{v₁} C']
variable {D' : Type u₂} [Category.{v₂} D']
variable {C : Type u₃} [Category.{v₃} C]
variable {D : Type u₄} [Category.{v₄} D]
variable {E : Type u₅} [Category.{v₅} E]

/-- Pasting a commuting square `η : q' ⋙ p ≅ p' ⋙ q` with postcomposition of the common
target `D` by a functor `e : D ⥤ E`. -/
@[expose]
def postcompSquareIso {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p ≅ p' ⋙ q) (e : D ⥤ E) :
    q' ⋙ (p ⋙ e) ≅ p' ⋙ (q ⋙ e) :=
  (Functor.associator q' p e).symm ≪≫
    Functor.isoWhiskerRight η e ≪≫
    Functor.associator p' q e

@[simp]
theorem postcompSquareIso_hom_app {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p ≅ p' ⋙ q) (e : D ⥤ E) (X : C') :
    (postcompSquareIso η e).hom.app X = e.map (η.hom.app X) := by
  simp [postcompSquareIso]

@[simp]
theorem postcompSquareIso_inv_app {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p ≅ p' ⋙ q) (e : D ⥤ E) (X : C') :
    (postcompSquareIso η e).inv.app X = e.map (η.inv.app X) := by
  simp [postcompSquareIso]

/-- Exact component formula for the push-pull transformation after postcomposing the common
target by an equivalence `E_eq : D ≌ E`. -/
theorem pushPullTransform_postcomp_app
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ≅ p' ⋙ q) (E_eq : D ≌ E) (X : D') :
    (pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
        (postcompSquareIso η E_eq.functor).hom).app X =
      qL.map (E_eq.unitIso.inv.app (p.obj X)) ≫ (pushPullTransform adj adj' η.hom).app X := by
  calc
    (pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
        (postcompSquareIso η E_eq.functor).hom).app X
      = (qL.map (E_eq.inverse.map (E_eq.functor.map (p.map (adj'.unit.app X)))) ≫
          qL.map (E_eq.inverse.map (E_eq.functor.map (η.hom.app (q'L.obj X)))) ≫
          qL.map (E_eq.unitIso.inv.app (q.obj (p'.obj (q'L.obj X))))) ≫
          adj.counit.app (p'.obj (q'L.obj X)) := by
        rw [pushPullTransform_app, postcompSquareIso_hom_app, Adjunction.comp_counit_app]
        simp only [Functor.comp_obj, Functor.comp_map, Equivalence.toAdjunction,
          Equivalence.symm_counit, Category.assoc]
        rfl
    _ = qL.map (E_eq.unitIso.inv.app (p.obj X) ≫
          (p.map (adj'.unit.app X) ≫ η.hom.app (q'L.obj X))) ≫
          adj.counit.app (p'.obj (q'L.obj X)) := by
        congr 1
        rw [← qL.map_comp, ← qL.map_comp]
        congr 1
        have hnat := E_eq.unitIso.inv.naturality (p.map (adj'.unit.app X) ≫ η.hom.app (q'L.obj X))
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat ⊢
        simpa only [Functor.map_comp, Category.assoc] using hnat
    _ = qL.map (E_eq.unitIso.inv.app (p.obj X)) ≫ (pushPullTransform adj adj' η.hom).app X := by
        rw [pushPullTransform_app]
        simp only [Functor.map_comp, Category.assoc]

/-- Invariance of `IsLeftAdjointable` under postcomposing the common target by an equivalence
of categories. -/
theorem isLeftAdjointable_postcomp_iff
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p ≅ p' ⋙ q) (e : D ⥤ E) [e.IsEquivalence] :
    IsLeftAdjointable (postcompSquareIso η e) ↔ IsLeftAdjointable η := by
  let E_eq : D ≌ E := e.asEquivalence
  have hEq (qL : D ⥤ C) (q'L : D' ⥤ C') (adj : qL ⊣ q) (adj' : q'L ⊣ q') :
      IsIso (pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
        (postcompSquareIso η e).hom) ↔ IsIso (pushPullTransform adj adj' η.hom) := by
    constructor
    · intro hIso
      have : ∀ X : D', IsIso ((pushPullTransform adj adj' η.hom).app X) := fun X ↦ by
        have hX : IsIso ((pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
            (postcompSquareIso η e).hom).app X) := inferInstance
        change IsIso ((pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
            (postcompSquareIso η E_eq.functor).hom).app X) at hX
        rw [pushPullTransform_postcomp_app adj adj' η E_eq X] at hX
        exact IsIso.of_isIso_comp_left (qL.map (E_eq.unitIso.inv.app (p.obj X))) _
      exact NatIso.isIso_of_isIso_app _
    · intro hIso
      have : ∀ X : D', IsIso ((pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
          (postcompSquareIso η e).hom).app X) := fun X ↦ by
        change IsIso ((pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
          (postcompSquareIso η E_eq.functor).hom).app X)
        rw [pushPullTransform_postcomp_app adj adj' η E_eq X]
        infer_instance
      exact NatIso.isIso_of_isIso_app _
  constructor
  · rintro ⟨qEL, q'L, adjE, adj', hIsoE⟩
    let adj : E_eq.functor ⋙ qEL ⊣ q :=
      (E_eq.toAdjunction.comp adjE).ofNatIsoRight
        (Functor.associator q E_eq.functor E_eq.inverse ≪≫
          Functor.isoWhiskerLeft q E_eq.unitIso.symm ≪≫
          q.rightUnitor)
    have hIsoComp : IsIso (pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
        (postcompSquareIso η e).hom) :=
      (isLeftAdjointable_iff_isIso_pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
        (postcompSquareIso η e)).1 ⟨qEL, q'L, adjE, adj', hIsoE⟩
    rw [isLeftAdjointable_iff_isIso_pushPullTransform adj adj' η]
    exact (hEq _ _ adj adj').1 hIsoComp
  · rintro ⟨qL, q'L, adj, adj', hIso⟩
    rw [isLeftAdjointable_iff_isIso_pushPullTransform (E_eq.symm.toAdjunction.comp adj) adj'
      (postcompSquareIso η e)]
    exact (hEq _ _ adj adj').2 hIso

/-- Exact component formula for `pushPullTransform` under conjugating all four legs by natural
isomorphisms with explicit equality of pasted commutativity witnesses. -/
theorem pushPullTransform_ofNatIso_app
    {p' p'₂ : C' ⥤ C} {q' q'₂ : C' ⥤ D'} {p p₂ : D' ⥤ D} {q q₂ : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (α' : p' ≅ p'₂) (β' : q' ≅ q'₂) (α : p ≅ p₂) (β : q ≅ q₂)
    (η : q' ⋙ p ⟶ p' ⋙ q) (η₂ : q'₂ ⋙ p₂ ⟶ p'₂ ⋙ q₂)
    (hw : (Functor.whiskerRight β'.hom p ≫ Functor.whiskerLeft q'₂ α.hom) ≫ η₂ =
      η ≫ Functor.whiskerRight α'.hom q ≫ Functor.whiskerLeft p'₂ β.hom)
    (X : D') :
    (pushPullTransform (adj.ofNatIsoRight β) (adj'.ofNatIsoRight β') η₂).app X =
      qL.map (α.inv.app X) ≫ (pushPullTransform adj adj' η).app X ≫ α'.hom.app (q'L.obj X) := by
  apply ((adj.ofNatIsoRight β).homEquiv (p₂.obj X) (p'₂.obj (q'L.obj X))).injective
  rw [adj_homEquiv_pushPullTransform, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  dsimp only [Functor.comp_obj]
  rw [adj_homEquiv_pushPullTransform]
  have hunit : (adj'.ofNatIsoRight β').unit.app X = adj'.unit.app X ≫ β'.hom.app (q'L.obj X) := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.homEquiv_id]
  have hwY : p₂.map (β'.hom.app (q'L.obj X)) ≫ η₂.app (q'L.obj X) =
      α.inv.app (q'.obj (q'L.obj X)) ≫ η.app (q'L.obj X) ≫
        q.map (α'.hom.app (q'L.obj X)) ≫ β.hom.app (p'₂.obj (q'L.obj X)) := by
    have h0 := congrArg (fun t : q' ⋙ p ⟶ p'₂ ⋙ q₂ ↦ t.app (q'L.obj X)) hw
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.assoc] at h0
    have hnatα := α.hom.naturality (β'.hom.app (q'L.obj X))
    rw [← Category.assoc, hnatα, Category.assoc] at h0
    have h1 := congrArg (fun f ↦ α.inv.app (q'.obj (q'L.obj X)) ≫ f) h0
    simpa only [Iso.inv_hom_id_app_assoc, Category.assoc] using h1
  rw [hunit, Functor.map_comp, Category.assoc, hwY]
  have hnatα := α.inv.naturality (adj'.unit.app X)
  dsimp only [Functor.comp_obj, Functor.id_obj] at hnatα
  simp only [Category.assoc]
  rw [← Category.assoc (p₂.map (adj'.unit.app X)), hnatα, Category.assoc]

/-- Invariance of `IsLeftAdjointable` under conjugating all four legs by natural isomorphisms
with explicit equality of pasted commutativity witnesses. -/
theorem isLeftAdjointable_iff_of_natIso
    {p' p'₂ : C' ⥤ C} {q' q'₂ : C' ⥤ D'} {p p₂ : D' ⥤ D} {q q₂ : C ⥤ D}
    (α' : p' ≅ p'₂) (β' : q' ≅ q'₂) (α : p ≅ p₂) (β : q ≅ q₂)
    (η : q' ⋙ p ≅ p' ⋙ q) (η₂ : q'₂ ⋙ p₂ ≅ p'₂ ⋙ q₂)
    (hw : (Functor.whiskerRight β'.hom p ≫ Functor.whiskerLeft q'₂ α.hom) ≫ η₂.hom =
      η.hom ≫ Functor.whiskerRight α'.hom q ≫ Functor.whiskerLeft p'₂ β.hom) :
    IsLeftAdjointable η ↔ IsLeftAdjointable η₂ := by
  have hEq (qL : D ⥤ C) (q'L : D' ⥤ C') (adj : qL ⊣ q) (adj' : q'L ⊣ q') :
      IsIso (pushPullTransform (adj.ofNatIsoRight β) (adj'.ofNatIsoRight β') η₂.hom) ↔
        IsIso (pushPullTransform adj adj' η.hom) := by
    constructor
    · intro hIso
      have : ∀ X : D', IsIso ((pushPullTransform adj adj' η.hom).app X) := fun X ↦ by
        have hX : IsIso ((pushPullTransform (adj.ofNatIsoRight β)
            (adj'.ofNatIsoRight β') η₂.hom).app X) := inferInstance
        rw [pushPullTransform_ofNatIso_app adj adj' α' β' α β η.hom η₂.hom hw X] at hX
        have hRight : IsIso ((pushPullTransform adj adj' η.hom).app X ≫ α'.hom.app (q'L.obj X)) :=
          IsIso.of_isIso_comp_left (qL.map (α.inv.app X)) _
        exact IsIso.of_isIso_comp_right _ (α'.hom.app (q'L.obj X))
      exact NatIso.isIso_of_isIso_app _
    · intro hIso
      have : ∀ X : D', IsIso ((pushPullTransform (adj.ofNatIsoRight β)
          (adj'.ofNatIsoRight β') η₂.hom).app X) := fun X ↦ by
        rw [pushPullTransform_ofNatIso_app adj adj' α' β' α β η.hom η₂.hom hw X]
        infer_instance
      exact NatIso.isIso_of_isIso_app _
  constructor
  · rintro ⟨qL, q'L, adj, adj', hIso⟩
    rw [isLeftAdjointable_iff_isIso_pushPullTransform
      (adj.ofNatIsoRight β) (adj'.ofNatIsoRight β') η₂]
    exact (hEq qL q'L adj adj').2 hIso
  · rintro ⟨qL, q'L, adj₂, adj'₂, hIso₂⟩
    let adj : qL ⊣ q := adj₂.ofNatIsoRight β.symm
    let adj' : q'L ⊣ q' := adj'₂.ofNatIsoRight β'.symm
    have hIso : IsIso (pushPullTransform (adj.ofNatIsoRight β) (adj'.ofNatIsoRight β') η₂.hom) :=
      (isLeftAdjointable_iff_isIso_pushPullTransform
        (adj.ofNatIsoRight β) (adj'.ofNatIsoRight β') η₂).1 ⟨qL, q'L, adj₂, adj'₂, hIso₂⟩
    rw [isLeftAdjointable_iff_isIso_pushPullTransform adj adj' η]
    exact (hEq qL q'L adj adj').1 hIso

/-- Invariance of `IsLeftAdjointable` under conjugating both target legs `p` and `q` by
natural isomorphisms, retaining explicit equality of pasted commutativity witnesses. -/
theorem isLeftAdjointable_iff_of_targetNatIso
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q q₂ : C ⥤ D}
    (α : p ≅ p₂) (β : q ≅ q₂)
    (η : q' ⋙ p ≅ p' ⋙ q) (η₂ : q' ⋙ p₂ ≅ p' ⋙ q₂)
    (hw : Functor.whiskerLeft q' α.hom ≫ η₂.hom = η.hom ≫ Functor.whiskerLeft p' β.hom) :
    IsLeftAdjointable η ↔ IsLeftAdjointable η₂ :=
  isLeftAdjointable_iff_of_natIso (Iso.refl p') (Iso.refl q') α β η η₂ (by
    simpa [Functor.whiskerRight_id] using hw)

/-- Invariance of `IsLeftAdjointable` under postcomposing the common target by an equivalence
`e : D ⥤ E` and conjugating both target legs by natural isomorphisms `α : p ⋙ e ≅ p₂`,
`β : q ⋙ e ≅ q₂`, retaining explicit equality of pasted commutativity witnesses. -/
theorem isLeftAdjointable_postcomp_conj_iff
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {p₂ : D' ⥤ E} {q₂ : C ⥤ E}
    (e : D ⥤ E) [e.IsEquivalence]
    (α : p ⋙ e ≅ p₂) (β : q ⋙ e ≅ q₂)
    (η : q' ⋙ p ≅ p' ⋙ q) (η₂ : q' ⋙ p₂ ≅ p' ⋙ q₂)
    (hw : Functor.whiskerLeft q' α.hom ≫ η₂.hom =
      (postcompSquareIso η e).hom ≫ Functor.whiskerLeft p' β.hom) :
    IsLeftAdjointable η ↔ IsLeftAdjointable η₂ :=
  (isLeftAdjointable_postcomp_iff η e).symm.trans
    (isLeftAdjointable_iff_of_targetNatIso α β (postcompSquareIso η e) η₂ hw)

/-- Iso-equality form of `isLeftAdjointable_postcomp_conj_iff`. -/
theorem isLeftAdjointable_postcomp_conj_iff_iso
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {p₂ : D' ⥤ E} {q₂ : C ⥤ E}
    (e : D ⥤ E) [e.IsEquivalence]
    (α : p ⋙ e ≅ p₂) (β : q ⋙ e ≅ q₂)
    (η : q' ⋙ p ≅ p' ⋙ q) (η₂ : q' ⋙ p₂ ≅ p' ⋙ q₂)
    (hw : η₂ = (Functor.isoWhiskerLeft q' α).symm ≪≫
      postcompSquareIso η e ≪≫ Functor.isoWhiskerLeft p' β) :
    IsLeftAdjointable η ↔ IsLeftAdjointable η₂ :=
  isLeftAdjointable_postcomp_conj_iff e α β η η₂ (by
    rw [hw]
    ext X
    simp)

/-- Invariance of `IsLeftAdjointable` under postcomposing the common target by an equivalence
`e : D ⥤ E` and conjugating all four legs by natural isomorphisms, retaining explicit
equality of pasted commutativity witnesses. -/
theorem isLeftAdjointable_postcomp_conj_four_iff
    {p' p'₂ : C' ⥤ C} {q' q'₂ : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {p₂ : D' ⥤ E} {q₂ : C ⥤ E}
    (e : D ⥤ E) [e.IsEquivalence]
    (α' : p' ≅ p'₂) (β' : q' ≅ q'₂) (α : p ⋙ e ≅ p₂) (β : q ⋙ e ≅ q₂)
    (η : q' ⋙ p ≅ p' ⋙ q) (η₂ : q'₂ ⋙ p₂ ≅ p'₂ ⋙ q₂)
    (hw : (Functor.whiskerRight β'.hom (p ⋙ e) ≫ Functor.whiskerLeft q'₂ α.hom) ≫ η₂.hom =
      (postcompSquareIso η e).hom ≫ Functor.whiskerRight α'.hom (q ⋙ e) ≫
        Functor.whiskerLeft p'₂ β.hom) :
    IsLeftAdjointable η ↔ IsLeftAdjointable η₂ :=
  (isLeftAdjointable_postcomp_iff η e).symm.trans
    (isLeftAdjointable_iff_of_natIso α' β' α β (postcompSquareIso η e) η₂ hw)

end OrdinaryInvariance

/-! ### Section 2: Quasicategories (`IsLeftAdjointableSquare`) -/

section QuasicategoryInvariance

universe u

/-- Canonical isomorphism `mapHomotopyCategory (f ≫ g) ≅ mapHomotopyCategory f ⋙ mapHomotopyCategory g`. -/
@[expose]
def hoCompIso {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) ≅ mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g))

/-- Commutativity witness on homotopy categories induced by a strict simplicial square
`w : p' ≫ q = q' ≫ p` (matching `StrictMate.strictComm`). -/
@[expose]
def strictSquareIso {C' D' C D : SSet.{u}}
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (w : p' ≫ q = q' ≫ p) :
    mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q :=
  eqToIso ((congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp q' p)).symm.trans
    ((congrArg mapHomotopyCategory w.symm).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp p' q))))

/-- Pasted commutativity witness on homotopy categories after postcomposing the common target
of a simplicial square by `e : D ⟶ E`. -/
@[expose]
def postcompSimplicialSquareIso {C' D' C D E : SSet.{u}}
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (e : D ⟶ E) :
    mapHomotopyCategory q' ⋙ mapHomotopyCategory (p ≫ e) ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory (q ≫ e) :=
  Functor.isoWhiskerLeft (mapHomotopyCategory q') (hoCompIso p e) ≪≫
    postcompSquareIso η (mapHomotopyCategory e) ≪≫
    (Functor.isoWhiskerLeft (mapHomotopyCategory p') (hoCompIso q e)).symm

/-- Postcomposing a strictly commuting square's witness by `e : D ⟶ E` yields the strict
witness of the postcomposed square. -/
theorem postcompSimplicialSquareIso_strictSquareIso {C' D' C D E : SSet.{u}}
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (w : p' ≫ q = q' ≫ p) (e : D ⟶ E) :
    postcompSimplicialSquareIso (strictSquareIso w) e =
      strictSquareIso (show p' ≫ (q ≫ e) = q' ≫ (p ≫ e) by
        rw [← Category.assoc, w, Category.assoc]) := by
  ext X
  simp [postcompSimplicialSquareIso, strictSquareIso, hoCompIso, eqToHom_map]

/-- Invariance of `IsLeftAdjointableSquare` under postcomposing the common target by a
categorical equivalence `e : D ⟶ E`. -/
theorem isLeftAdjointableSquare_postcomp_iff {C' D' C D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    {e : D ⟶ E} (he : categoricalEquivalences e) :
    IsLeftAdjointableSquare (p' := p') (q' := q') (p := p ≫ e) (q := q ≫ e)
      (postcompSimplicialSquareIso η e) ↔
    IsLeftAdjointableSquare η := by
  have : (mapHomotopyCategory e).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  exact (isLeftAdjointable_postcomp_conj_iff_iso (mapHomotopyCategory e)
    (hoCompIso p e).symm (hoCompIso q e).symm η (postcompSimplicialSquareIso η e)
    (by
      ext X
      simp [postcompSimplicialSquareIso])).symm

/-- Invariance of `IsLeftAdjointableSquare` under conjugating both target legs by natural
isomorphisms, retaining explicit equality of pasted commutativity witnesses. -/
theorem isLeftAdjointableSquare_iff_of_targetNatIso {C' D' C D : SSet.{u}}
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p p₂ : D' ⟶ D} {q q₂ : C ⟶ D}
    (α : mapHomotopyCategory p ≅ mapHomotopyCategory p₂)
    (β : mapHomotopyCategory q ≅ mapHomotopyCategory q₂)
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (η₂ : mapHomotopyCategory q' ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q₂)
    (hw : Functor.whiskerLeft (mapHomotopyCategory q') α.hom ≫ η₂.hom =
      η.hom ≫ Functor.whiskerLeft (mapHomotopyCategory p') β.hom) :
    IsLeftAdjointableSquare η ↔ IsLeftAdjointableSquare η₂ :=
  isLeftAdjointable_iff_of_targetNatIso α β η η₂ hw

/-- Invariance of `IsLeftAdjointableSquare` under conjugating all four legs by natural
isomorphisms, retaining explicit equality of pasted commutativity witnesses. -/
theorem isLeftAdjointableSquare_iff_of_natIso {C' D' C D : SSet.{u}}
    {p' p'₂ : C' ⟶ C} {q' q'₂ : C' ⟶ D'} {p p₂ : D' ⟶ D} {q q₂ : C ⟶ D}
    (α' : mapHomotopyCategory p' ≅ mapHomotopyCategory p'₂)
    (β' : mapHomotopyCategory q' ≅ mapHomotopyCategory q'₂)
    (α : mapHomotopyCategory p ≅ mapHomotopyCategory p₂)
    (β : mapHomotopyCategory q ≅ mapHomotopyCategory q₂)
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (η₂ : mapHomotopyCategory q'₂ ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p'₂ ⋙ mapHomotopyCategory q₂)
    (hw : (Functor.whiskerRight β'.hom (mapHomotopyCategory p) ≫
        Functor.whiskerLeft (mapHomotopyCategory q'₂) α.hom) ≫ η₂.hom =
      η.hom ≫ Functor.whiskerRight α'.hom (mapHomotopyCategory q) ≫
        Functor.whiskerLeft (mapHomotopyCategory p'₂) β.hom) :
    IsLeftAdjointableSquare η ↔ IsLeftAdjointableSquare η₂ :=
  isLeftAdjointable_iff_of_natIso α' β' α β η η₂ hw

/-- Main invariance theorem (simplicial-composite leg form): `IsLeftAdjointableSquare` is
invariant under postcomposing the common target by a categorical equivalence `e : D ⟶ E`
and conjugating both legs `p ≫ e`, `q ≫ e` by natural isomorphisms `α`, `β`, retaining
explicit equality of the pasted commutativity witnesses. -/
theorem isLeftAdjointableSquare_postcomp_conj_iff {C' D' C D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    {p₂ : D' ⟶ E} {q₂ : C ⟶ E}
    {e : D ⟶ E} (he : categoricalEquivalences e)
    (α : mapHomotopyCategory (p ≫ e) ≅ mapHomotopyCategory p₂)
    (β : mapHomotopyCategory (q ≫ e) ≅ mapHomotopyCategory q₂)
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (η₂ : mapHomotopyCategory q' ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q₂)
    (hw : Functor.whiskerLeft (mapHomotopyCategory q') α.hom ≫ η₂.hom =
      (postcompSimplicialSquareIso η e).hom ≫
        Functor.whiskerLeft (mapHomotopyCategory p') β.hom) :
    IsLeftAdjointableSquare η ↔ IsLeftAdjointableSquare η₂ :=
  (isLeftAdjointableSquare_postcomp_iff η he).symm.trans
    (isLeftAdjointableSquare_iff_of_targetNatIso α β (postcompSimplicialSquareIso η e) η₂ hw)

/-- Iso-equality form of `isLeftAdjointableSquare_postcomp_conj_iff`. -/
theorem isLeftAdjointableSquare_postcomp_conj_iff_iso {C' D' C D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    {p₂ : D' ⟶ E} {q₂ : C ⟶ E}
    {e : D ⟶ E} (he : categoricalEquivalences e)
    (α : mapHomotopyCategory (p ≫ e) ≅ mapHomotopyCategory p₂)
    (β : mapHomotopyCategory (q ≫ e) ≅ mapHomotopyCategory q₂)
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (η₂ : mapHomotopyCategory q' ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q₂)
    (hw : η₂ = (Functor.isoWhiskerLeft (mapHomotopyCategory q') α).symm ≪≫
      postcompSimplicialSquareIso η e ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory p') β) :
    IsLeftAdjointableSquare η ↔ IsLeftAdjointableSquare η₂ :=
  isLeftAdjointableSquare_postcomp_conj_iff he α β η η₂ (by
    rw [hw]
    ext X
    simp)

/-- Main invariance theorem (functor-composite leg form): `IsLeftAdjointableSquare` is
invariant under postcomposing the common target by a categorical equivalence `e : D ⟶ E`
and conjugating `mapHomotopyCategory p ⋙ mapHomotopyCategory e`,
`mapHomotopyCategory q ⋙ mapHomotopyCategory e` by natural isomorphisms `α`, `β`,
retaining explicit equality of the pasted commutativity witnesses. -/
theorem isLeftAdjointableSquare_postcomp_functorConj_iff {C' D' C D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    {p₂ : D' ⟶ E} {q₂ : C ⟶ E}
    {e : D ⟶ E} (he : categoricalEquivalences e)
    (α : mapHomotopyCategory p ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory p₂)
    (β : mapHomotopyCategory q ⋙ mapHomotopyCategory e ≅ mapHomotopyCategory q₂)
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (η₂ : mapHomotopyCategory q' ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q₂)
    (hw : Functor.whiskerLeft (mapHomotopyCategory q') α.hom ≫ η₂.hom =
      (postcompSquareIso η (mapHomotopyCategory e)).hom ≫
        Functor.whiskerLeft (mapHomotopyCategory p') β.hom) :
    IsLeftAdjointableSquare η ↔ IsLeftAdjointableSquare η₂ := by
  have : (mapHomotopyCategory e).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  exact isLeftAdjointable_postcomp_conj_iff (mapHomotopyCategory e) α β η η₂ hw

/-- Four-leg version of `isLeftAdjointableSquare_postcomp_conj_iff`: invariance under
postcomposing the common target by a categorical equivalence `e : D ⟶ E` and conjugating
all four legs by natural isomorphisms, retaining explicit equality of pasted witnesses. -/
theorem isLeftAdjointableSquare_postcomp_conj_four_iff {C' D' C D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory]
    {p' p'₂ : C' ⟶ C} {q' q'₂ : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    {p₂ : D' ⟶ E} {q₂ : C ⟶ E}
    {e : D ⟶ E} (he : categoricalEquivalences e)
    (α' : mapHomotopyCategory p' ≅ mapHomotopyCategory p'₂)
    (β' : mapHomotopyCategory q' ≅ mapHomotopyCategory q'₂)
    (α : mapHomotopyCategory (p ≫ e) ≅ mapHomotopyCategory p₂)
    (β : mapHomotopyCategory (q ≫ e) ≅ mapHomotopyCategory q₂)
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (η₂ : mapHomotopyCategory q'₂ ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p'₂ ⋙ mapHomotopyCategory q₂)
    (hw : (Functor.whiskerRight β'.hom (mapHomotopyCategory (p ≫ e)) ≫
        Functor.whiskerLeft (mapHomotopyCategory q'₂) α.hom) ≫ η₂.hom =
      (postcompSimplicialSquareIso η e).hom ≫
        Functor.whiskerRight α'.hom (mapHomotopyCategory (q ≫ e)) ≫
        Functor.whiskerLeft (mapHomotopyCategory p'₂) β.hom) :
    IsLeftAdjointableSquare η ↔ IsLeftAdjointableSquare η₂ :=
  (isLeftAdjointableSquare_postcomp_iff η he).symm.trans
    (isLeftAdjointableSquare_iff_of_natIso α' β' α β (postcompSimplicialSquareIso η e) η₂ hw)

/-- Direct specialization for transporting `StrictMate` (whose source square commutes strictly
via `w : p' ≫ q = q' ≫ p`) to a target square with legs `p₂, q₂` and witness `η₂`. -/
theorem isLeftAdjointableSquare_of_strict_postcomp_conj {C' D' C D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    {p₂ : D' ⟶ E} {q₂ : C ⟶ E}
    (w : p' ≫ q = q' ≫ p)
    {e : D ⟶ E} (he : categoricalEquivalences e)
    (α : mapHomotopyCategory (p ≫ e) ≅ mapHomotopyCategory p₂)
    (β : mapHomotopyCategory (q ≫ e) ≅ mapHomotopyCategory q₂)
    (η₂ : mapHomotopyCategory q' ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q₂)
    (hw : Functor.whiskerLeft (mapHomotopyCategory q') α.hom ≫ η₂.hom =
      (strictSquareIso (show p' ≫ (q ≫ e) = q' ≫ (p ≫ e) by
        rw [← Category.assoc, w, Category.assoc])).hom ≫
        Functor.whiskerLeft (mapHomotopyCategory p') β.hom) :
    IsLeftAdjointableSquare (p' := p') (q' := q') (p := p) (q := q) (strictSquareIso w) ↔
      IsLeftAdjointableSquare η₂ :=
  isLeftAdjointableSquare_postcomp_conj_iff he α β (strictSquareIso w) η₂ (by
    rwa [postcompSimplicialSquareIso_strictSquareIso])

/-- Simplicial-homotopy leg conjugation variant: when the natural isomorphisms comparing
`p ≫ e` to `p₂` and `q ≫ e` to `q₂` arise from invertible simplicial homotopies via
`homotopyNatIsoOfHomotopy`. -/
theorem isLeftAdjointableSquare_postcomp_homotopyConj_iff {C' D' C D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    {p₂ : D' ⟶ E} {q₂ : C ⟶ E}
    {e : D ⟶ E} (he : categoricalEquivalences e)
    (Hp : SSet.Homotopy (p ≫ e) p₂)
    (hHp : ∀ x : D' _⦋0⦌,
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy Hp.toSimplicialObjectHomotopy x)))
    (Hq : SSet.Homotopy (q ≫ e) q₂)
    (hHq : ∀ x : C _⦋0⦌,
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy Hq.toSimplicialObjectHomotopy x)))
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q)
    (η₂ : mapHomotopyCategory q' ⋙ mapHomotopyCategory p₂ ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q₂)
    (hw : Functor.whiskerLeft (mapHomotopyCategory q') (homotopyNatIsoOfHomotopy Hp hHp).hom ≫
        η₂.hom =
      (postcompSimplicialSquareIso η e).hom ≫
        Functor.whiskerLeft (mapHomotopyCategory p') (homotopyNatIsoOfHomotopy Hq hHq).hom) :
    IsLeftAdjointableSquare η ↔ IsLeftAdjointableSquare η₂ :=
  isLeftAdjointableSquare_postcomp_conj_iff he
    (homotopyNatIsoOfHomotopy Hp hHp) (homotopyNatIsoOfHomotopy Hq hHq) η η₂ hw

end QuasicategoryInvariance

/-! ### Section 3: Moving (nonconstant) quasicategory check -/

section MovingExample

private def endpointLift (v : coherentIso.{0} _⦋0⦌) :
    (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ coherentIso.{0} :=
  lift (𝟙 Δ[1]) (SSet.const v)

private theorem quasicategory_tensor_local (A B : SSet.{0}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory where
  hornFilling' := fun _ _ σ₀ h0 hn ↦ by
    obtain ⟨g₁, hg₁⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ fst A B)
    obtain ⟨g₂, hg₂⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ snd A B)
    exact ⟨lift g₁ g₂, by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hg₁]
      · rw [Category.assoc, lift_snd, hg₂]⟩

private theorem endpointLift_categoricalEquivalence :
    categoricalEquivalences (endpointLift coherentIso.x₀) := by
  have hrlp : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (fst (Δ[1] : SSet.{0}) coherentIso.{0}) := by
    intro A B i hi
    refine ⟨fun {u b} sq ↦ ?_⟩
    have sq₂ : CommSq (u ≫ snd (Δ[1] : SSet.{0}) coherentIso.{0}) i
        (Limits.terminal.from coherentIso.{0}) (Limits.terminal.from B) :=
      ⟨Limits.terminal.hom_ext _ _⟩
    have : HasLiftingProperty i (Limits.terminal.from coherentIso.{0}) :=
      coherentIso.rlp_terminal_from i hi
    obtain ⟨⟨l, hl, _⟩⟩ := HasLiftingProperty.sq_hasLift sq₂
    refine ⟨⟨lift b l, ?_, lift_fst b l⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, sq.w]
    · rw [Category.assoc, lift_snd, hl]
  have hf : categoricalEquivalences (fst (Δ[1] : SSet.{0}) coherentIso.{0}) :=
    categoricalEquivalence_of_rlp_monomorphisms hrlp
  exact categoricalEquivalences.of_postcomp (endpointLift coherentIso.x₀)
    (fst (Δ[1] : SSet.{0}) coherentIso.{0}) hf
    (by
      have hcomp : endpointLift coherentIso.x₀ ≫ fst (Δ[1] : SSet.{0}) coherentIso.{0} =
          𝟙 (Δ[1] : SSet.{0}) := lift_fst _ _
      rw [hcomp]
      exact categoricalEquivalences.id_mem _)

private theorem delta0_subsingleton (a b : (Δ[0] : SSet.{0}) _⦋0⦌) : a = b :=
  stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)

/-- Moving (nonconstant) witness: transporting left adjointability of the nontrivial
non-equivalence adjunction `L ⊣ δ 0 : Δ[0] ⟶ Δ[1]` across the non-invertible categorical
equivalence `e : Δ[1] ⟶ Δ[1] ⊗ coherentIso` (`x₀`-slice) and conjugating both target legs
by the nontrivial natural isomorphisms to the distinct `x₁`-slice legs (`p ≫ e ≠ p₂`,
`q ≫ e ≠ q₂`). -/
example :
    let q : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
    let e := endpointLift coherentIso.x₀
    let p₂ := endpointLift coherentIso.x₁
    let q₂ := q ≫ endpointLift coherentIso.x₁
    (𝟙 (Δ[1] : SSet.{0}) ≫ e ≠ p₂) ∧ (q ≫ e ≠ q₂) ∧
      IsLeftAdjointableSquare (p' := 𝟙 Δ[0]) (q' := q) (p := p₂) (q := q₂)
        (strictSquareIso (show 𝟙 Δ[0] ≫ q₂ = q ≫ p₂ by rw [Category.id_comp])) := by
  intro q e p₂ q₂
  have : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso.{0}))
  have : ((Δ[1] : SSet.{0}) ⊗ coherentIso.{0}).Quasicategory :=
    quasicategory_tensor_local Δ[1] coherentIso.{0}
  have hne : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} := by
    intro h
    exact Bool.false_ne_true (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (z.obj 0)) h)
  have hpne : 𝟙 (Δ[1] : SSet.{0}) ≫ e ≠ p₂ := by
    intro h
    have h0 := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ coherentIso.{0} ↦
      (f ≫ snd (Δ[1] : SSet.{0}) coherentIso.{0}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
    simp only [Category.id_comp, e, p₂, endpointLift, lift_snd] at h0
    exact hne h0
  have hqne : q ≫ e ≠ q₂ := by
    intro h
    have h0 := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ⊗ coherentIso.{0} ↦
      (f ≫ snd (Δ[1] : SSet.{0}) coherentIso.{0}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
    simp only [Category.assoc, e, q₂, endpointLift, lift_snd, SSet.comp_const] at h0
    exact hne h0
  refine ⟨hpne, hqne, ?_⟩
  let w : (𝟙 (Δ[0] : SSet.{0})) ≫ q = q ≫ (𝟙 (Δ[1] : SSet.{0})) := by simp
  let w₂ : (𝟙 (Δ[0] : SSet.{0})) ≫ q₂ = q ≫ p₂ := by rw [Category.id_comp]
  -- Nontrivial natural isomorphism `α : mapHomotopyCategory (𝟙 ≫ e) ≅ mapHomotopyCategory p₂`
  -- from the coherent isomorphism family `curry (β_ coherentIso Δ[1]).hom`.
  let fam : (Δ[1] : SSet.{0}) ⟶
      (ihom coherentIso.{0}).obj ((Δ[1] : SSet.{0}) ⊗ coherentIso.{0}) :=
    MonoidalClosed.curry (β_ coherentIso.{0} (Δ[1] : SSet.{0})).hom
  have hfam (v : coherentIso.{0} _⦋0⦌) :
      fam ≫ coherentIsoEvaluation ((Δ[1] : SSet.{0}) ⊗ coherentIso.{0}) v = endpointLift v := by
    rw [comp_coherentIsoEvaluation, MonoidalClosed.uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · simp [endpointLift]
    · simp [endpointLift]
  let α : mapHomotopyCategory (𝟙 (Δ[1] : SSet.{0}) ≫ e) ≅ mapHomotopyCategory p₂ :=
    hoFunctorMapIsoOfCoherentHomotopy fam
      ((hfam coherentIso.x₀).trans (Category.id_comp e).symm)
      (hfam coherentIso.x₁)
  let β : mapHomotopyCategory (q ≫ e) ≅ mapHomotopyCategory q₂ :=
    hoCompIso q e ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory q)
        (eqToIso (congrArg mapHomotopyCategory (Category.id_comp e).symm) ≪≫ α) ≪≫
      (hoCompIso q p₂).symm
  -- Build the non-equivalence adjunction `mapHomotopyCategory t ⊣ mapHomotopyCategory q`.
  let t : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
  have hDelta0Unique : ∀ (a b : (Δ[0] : SSet.{0}).HomotopyCategory), Unique (a ⟶ b) := by
    intro a b
    induction a using HomotopyCategory.rec with
    | mk x =>
      induction b using HomotopyCategory.rec with
      | mk y =>
        have hxy : x = y := delta0_subsingleton x y
        subst hxy
        exact
          { default := 𝟙 _
            uniq := fun f ↦ by
              have hrec : ∀ {u v : (Δ[0] : SSet.{0}).HomotopyCategory} (m : u ⟶ v),
                  m = eqToHom (by
                    induction u using HomotopyCategory.rec with
                    | mk a =>
                      induction v using HomotopyCategory.rec with
                      | mk b => exact congrArg HomotopyCategory.mk (delta0_subsingleton a b)) := by
                intro u v m
                induction m using SSet.HomotopyCategory.hom_rec with
                | homMk edge =>
                  rename_i a' b'
                  have hab : a' = b' := delta0_subsingleton a' b'
                  subst hab
                  have he : edge = Edge.id a' := by
                    apply Edge.ext
                    apply stdSimplex.ext
                    intro k
                    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
                  rw [he, HomotopyCategory.homMk_id]
                  rfl
                | comp _ _ h₁ h₂ => rw [h₁, h₂, eqToHom_trans]
              exact hrec f }
  have hDelta1Edge : ∀ (x : (Δ[1] : SSet.{0}) _⦋0⦌),
      (Δ[1] : SSet.{0}).Edge x (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := fun x ↦ by
    have hq1 : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [hq1]
    match h : stdSimplex.obj₀Equiv x with
    | ⟨0, _⟩ =>
      have hx0 : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm)
      rw [hx0]
      exact Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
        (by
          apply stdSimplex.obj₀Equiv.injective
          rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
          rfl)
        (by
          apply stdSimplex.obj₀Equiv.injective
          rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
          rfl)
    | ⟨1, _⟩ =>
      have hx1 : x = stdSimplex.obj₀Equiv.symm 1 :=
        stdSimplex.obj₀Equiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm)
      rw [hx1]
      exact Edge.id _
  have hHomMkSurj : ∀ {a b : (Δ[1] : SSet.{0}).HomotopyCategory} (m : a ⟶ b),
      ∃ e' : (Δ[1] : SSet.{0}).Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e' = m := by
    intro a b m
    induction m using SSet.HomotopyCategory.hom_rec with
    | homMk e' => exact ⟨e', rfl⟩
    | comp _ _ h₁ h₂ =>
      obtain ⟨e₁, rfl⟩ := h₁
      obtain ⟨e₂, rfl⟩ := h₂
      obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
      exact ⟨Edge.ofTruncated p,
        (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩
  have hDelta1ToOne : ∀ (x : (Δ[1] : SSet.{0}).HomotopyCategory),
      Unique (x ⟶ (mapHomotopyCategory q).obj (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0))) := by
    intro x
    induction x using HomotopyCategory.rec with
    | mk x =>
      let u := hDelta1Edge x
      refine ⟨⟨HomotopyCategory.homMk u⟩, fun f ↦ ?_⟩
      obtain ⟨edge, rfl⟩ := hHomMkSurj f
      have heq : edge = u := by
        apply Edge.ext
        apply stdSimplex.ext
        intro k
        fin_cases k
        · exact congrArg stdSimplex.obj₀Equiv (edge.src_eq.trans u.src_eq.symm)
        · exact congrArg stdSimplex.obj₀Equiv (edge.tgt_eq.trans u.tgt_eq.symm)
      rw [heq]
      rfl
  have hDelta0Obj : ∀ (y : (Δ[0] : SSet.{0}).HomotopyCategory),
      y = HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0) := by
    intro y
    induction y using HomotopyCategory.rec with
    | mk y => exact congrArg HomotopyCategory.mk (delta0_subsingleton y _)
  let adj : mapHomotopyCategory t ⊣ mapHomotopyCategory q :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X Y ↦
          { toFun := fun _ ↦ (hDelta1ToOne X).default ≫
              (mapHomotopyCategory q).map (eqToHom (hDelta0Obj Y).symm)
            invFun := fun _ ↦ (hDelta0Unique _ _).default
            left_inv := fun _ ↦ ((hDelta0Unique _ _).uniq _).symm
            right_inv := fun f ↦ by
              have hY := hDelta0Obj Y
              subst hY
              simpa using ((hDelta1ToOne X).uniq f).symm }
        homEquiv_naturality_left_symm := fun _ _ ↦
          ((hDelta0Unique _ _).uniq _).trans ((hDelta0Unique _ _).uniq _).symm
        homEquiv_naturality_right := fun {X _ Y'} _ _ ↦ by
          have hY' := hDelta0Obj Y'
          subst hY'
          exact ((hDelta1ToOne X).uniq _).trans ((hDelta1ToOne X).uniq _).symm }
  have hBase : IsLeftAdjointableSquare (p' := 𝟙 Δ[0]) (q' := q) (p := 𝟙 Δ[1]) (q := q)
      (strictSquareIso w) := by
    rw [IsLeftAdjointableSquare, isLeftAdjointable_iff_isIso_pushPullTransform adj adj]
    have : ∀ X : (Δ[1] : SSet.{0}).HomotopyCategory,
        IsIso ((pushPullTransform adj adj (strictSquareIso w).hom).app X) := fun X ↦ by
      have hEq : (pushPullTransform adj adj (strictSquareIso w).hom).app X =
          eqToHom ((hDelta0Obj _).trans (hDelta0Obj _).symm) :=
        ((hDelta0Unique _ _).uniq _).trans ((hDelta0Unique _ _).uniq _).symm
      rw [hEq]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  refine (isLeftAdjointableSquare_of_strict_postcomp_conj w
    endpointLift_categoricalEquivalence α β (strictSquareIso w₂) ?_).1 hBase
  ext X
  have hid : (mapHomotopyCategory (𝟙 (Δ[0] : SSet.{0}))).obj X = X := by
    have h : mapHomotopyCategory (𝟙 (Δ[0] : SSet.{0})) = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id (Δ[0] : SSet.{0}))
    rw [h]
    rfl
  have hnat := α.hom.naturality (eqToHom (congrArg (mapHomotopyCategory q).obj hid.symm))
  simp only [eqToHom_map] at hnat
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, strictSquareIso, hoCompIso, β,
    Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_app, Category.assoc, eqToHom_trans_assoc]
  rw [← Category.assoc (eqToHom _), hnat, Category.assoc, eqToHom_trans]

end MovingExample

end

end HigherToposTheory.ShiftSection
