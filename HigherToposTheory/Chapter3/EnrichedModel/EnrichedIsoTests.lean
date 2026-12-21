module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomTests
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedPoints
public import HigherToposTheory.Chapter3.EnrichedModel.TypeTests

@[expose] public section

open CategoryTheory Limits ConcreteCategory MonoidalCategory HomotopicalAlgebra MorphismProperty

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

abbrev HoBase := LocalizedMonoidal (weakEquivalences V).Q
  (weakEquivalences V) (Iso.refl _)

abbrev HoEnr (C : Enr (V := V)) :=
  ForgetEnrichment (HoBase (V := V)) (TransportEnrichment (homotopyBase V) C)

abbrev forwardPoints : Pairs V ⥤ Type w :=
  pairHoms ⋙ localizedPoints (𝟙_ V)

abbrev toHo (C : Enr (V := V)) (a : C) : HoEnr C :=
  ForgetEnrichment.of (HoBase (V := V))
    (C := TransportEnrichment (homotopyBase V) C) a

def hoHomEquiv (C : Enr (V := V)) (x y : C) :
    (toHo C x ⟶ toHo C y) ≃ smallLocalizedHom (𝟙_ V) (x ⟶[V] y) :=
  shrinkLocalizedHom (𝟙_ V) (x ⟶[V] y)

def swapPair : pairs (V := V) ⟶ pairs where
  app _ := ↾fun x ↦ (x.2,x.1)
  naturality _ _ _ := rfl

def diagPair (fst : Bool) : pairs (V := V) ⟶ pairs where
  app _ := ↾fun x ↦ match fst with
    | true => (x.1,x.1)
    | false => (x.2,x.2)
  naturality _ _ _ := by cases fst <;> rfl

abbrev swapped : Pairs V ⥤ Pairs V :=
  elementTransform (F := 𝟭 _) swapPair

abbrev diagonal (fst : Bool) : Pairs V ⥤ Pairs V :=
  elementTransform (F := 𝟭 _) (diagPair fst)

abbrev backwardPoints : Pairs V ⥤ Type w := swapped ⋙ forwardPoints

abbrev endPoints (fst : Bool) : Pairs V ⥤ Type w := diagonal fst ⋙ forwardPoints

set_option backward.isDefEq.respectTransparency false in
theorem forwardPoints_map {C D : Enr (V := V)} (F : C ⟶ D) (a b : C) (c d : D)
    (e : F.obj a = c) (e' : F.obj b = d) (x : toHo C a ⟶ toHo C b) :
    forwardPoints.map (onPair F (a,b) (c,d) (Prod.ext e e')) (hoHomEquiv C a b x) =
      hoHomEquiv D c d
        (eqToHom (C := HoEnr D) e.symm ≫ (forgetHo F).map x ≫ eqToHom (C := HoEnr D) e') := by
  subst c d
  change (localizedPoints (𝟙_ V)).map
      (pairHoms.map (onPair F (a,b) (F.obj a,F.obj b) rfl)) (hoHomEquiv C a b x) = _
  rw [pairHoms_map_rfl]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change shrinkLocalizedHom _ _ ((shrinkLocalizedHom _ _).symm (shrinkLocalizedHom _ _ x) ≫
    (homotopyBase V).map (F.map a b)) =
      shrinkLocalizedHom _ _ (x ≫ (homotopyBase V).map (F.map a b))
  rw [Equiv.symm_apply_apply]

private theorem forwardPoints_map_hom {p q : Pairs V} (m : p ⟶ q)
    (x : toHo p.obj p.val.1 ⟶ toHo p.obj p.val.2) :
    forwardPoints.map m (hoHomEquiv p.obj p.val.1 p.val.2 x) =
      hoHomEquiv q.obj q.val.1 q.val.2
        (eqToHom (C := HoEnr q.obj) (congrArg Prod.fst m.map_val).symm ≫
          (forgetHo m.hom).map x ≫ eqToHom (C := HoEnr q.obj) (congrArg Prod.snd m.map_val)) :=
  forwardPoints_map m.hom p.val.1 p.val.2 q.val.1 q.val.2
    (congrArg Prod.fst m.map_val) (congrArg Prod.snd m.map_val) x

set_option backward.isDefEq.respectTransparency false in
private theorem compose_map_pair {C D : Enr (V := V)} (F : C ⟶ D) {a b : C} {c d : D}
    (e : F.obj a = c) (e' : F.obj b = d)
    (x : toHo C a ⟶ toHo C b) (y : toHo C b ⟶ toHo C a) :
    (eqToHom (C := HoEnr D) e.symm ≫ (forgetHo F).map x ≫ eqToHom (C := HoEnr D) e') ≫
      (eqToHom (C := HoEnr D) e'.symm ≫ (forgetHo F).map y ≫ eqToHom (C := HoEnr D) e) =
    eqToHom (C := HoEnr D) e.symm ≫ (forgetHo F).map (x ≫ y) ≫ eqToHom (C := HoEnr D) e := by
  subst c d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp]

abbrev inversePairCandidates : Pairs V ⥤ Type w :=
  testProduct forwardPoints backwardPoints

set_option backward.isDefEq.respectTransparency false in
def composeCandidates (fst : Bool) : inversePairCandidates (V := V) ⟶ endPoints fst where
  app p := ↾fun z ↦
    let f := (hoHomEquiv p.obj p.val.1 p.val.2).symm z.1
    let g := (hoHomEquiv p.obj p.val.2 p.val.1).symm z.2
    match fst with
    | true => hoHomEquiv p.obj p.val.1 p.val.1 (f ≫ g)
    | false => hoHomEquiv p.obj p.val.2 p.val.2 (g ≫ f)
  naturality p q m := by
    ext z
    let e := congrArg Prod.fst m.map_val
    let e' := congrArg Prod.snd m.map_val
    let x := (hoHomEquiv p.obj p.val.1 p.val.2).symm z.1
    let y := (hoHomEquiv p.obj p.val.2 p.val.1).symm z.2
    have h₀ := forwardPoints_map_hom m x
    have h₁ : forwardPoints.map (swapped.map m) (hoHomEquiv p.obj p.val.2 p.val.1 y) =
        hoHomEquiv q.obj q.val.2 q.val.1
          (eqToHom (C := HoEnr q.obj) e'.symm ≫ (forgetHo m.hom).map y ≫
            eqToHom (C := HoEnr q.obj) e) := forwardPoints_map_hom (swapped.map m) y
    rw [show hoHomEquiv p.obj p.val.1 p.val.2 x = z.1 from Equiv.apply_symm_apply _ _] at h₀
    rw [show hoHomEquiv p.obj p.val.2 p.val.1 y = z.2 from Equiv.apply_symm_apply _ _] at h₁
    cases fst
    · change hoHomEquiv q.obj q.val.2 q.val.2
        ((hoHomEquiv q.obj q.val.2 q.val.1).symm
          (forwardPoints.map (swapped.map m) z.2) ≫
          (hoHomEquiv q.obj q.val.1 q.val.2).symm
            (forwardPoints.map m z.1)) =
        forwardPoints.map ((diagonal false).map m) (hoHomEquiv p.obj p.val.2 p.val.2 (y ≫ x))
      have hcomp := compose_map_pair m.hom e' e y x
      have ha := forwardPoints_map_hom ((diagonal false).map m) (y ≫ x)
      exact (congrArg (hoHomEquiv q.obj q.val.2 q.val.2)
        ((congrArg₂ (· ≫ ·)
          ((congrArg (hoHomEquiv q.obj q.val.2 q.val.1).symm h₁).trans
            (Equiv.symm_apply_apply _ _))
          ((congrArg (hoHomEquiv q.obj q.val.1 q.val.2).symm h₀).trans
            (Equiv.symm_apply_apply _ _))).trans hcomp)).trans ha.symm
    · change hoHomEquiv q.obj q.val.1 q.val.1
        ((hoHomEquiv q.obj q.val.1 q.val.2).symm
          (forwardPoints.map m z.1) ≫
          (hoHomEquiv q.obj q.val.2 q.val.1).symm
            (forwardPoints.map (swapped.map m) z.2)) =
        forwardPoints.map ((diagonal true).map m) (hoHomEquiv p.obj p.val.1 p.val.1 (x ≫ y))
      have hcomp := compose_map_pair m.hom e e' x y
      have ha := forwardPoints_map_hom ((diagonal true).map m) (x ≫ y)
      exact (congrArg (hoHomEquiv q.obj q.val.1 q.val.1)
        ((congrArg₂ (· ≫ ·)
          ((congrArg (hoHomEquiv q.obj q.val.1 q.val.2).symm h₀).trans
            (Equiv.symm_apply_apply _ _))
          ((congrArg (hoHomEquiv q.obj q.val.2 q.val.1).symm h₁).trans
            (Equiv.symm_apply_apply _ _))).trans hcomp)).trans ha.symm

private theorem map_id_conjugated {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {x : A} {y : B} (e : F.obj x = y) :
    𝟙 y = eqToHom e.symm ≫ F.map (𝟙 x) ≫ eqToHom e := by
  subst y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (F.map_id x).symm

set_option backward.isDefEq.respectTransparency false in
def identityCandidates (fst : Bool) : inversePairCandidates (V := V) ⟶ endPoints fst where
  app p := ↾fun _ ↦ match fst with
    | true => hoHomEquiv p.obj p.val.1 p.val.1 (𝟙 _)
    | false => hoHomEquiv p.obj p.val.2 p.val.2 (𝟙 _)
  naturality p q m := by
    ext z
    cases fst
    · change hoHomEquiv q.obj q.val.2 q.val.2 (𝟙 _) =
        forwardPoints.map ((diagonal false).map m) (hoHomEquiv p.obj p.val.2 p.val.2 (𝟙 _))
      have h := forwardPoints_map_hom ((diagonal false).map m) (𝟙 (toHo p.obj p.val.2))
      let e : (forgetHo m.hom).obj (toHo p.obj p.val.2) = toHo q.obj q.val.2 :=
        congrArg Prod.snd m.map_val
      have h' := map_id_conjugated (forgetHo m.hom) e
      exact (congrArg (hoHomEquiv q.obj q.val.2 q.val.2) h').trans h.symm
    · change hoHomEquiv q.obj q.val.1 q.val.1 (𝟙 _) =
        forwardPoints.map ((diagonal true).map m) (hoHomEquiv p.obj p.val.1 p.val.1 (𝟙 _))
      have h := forwardPoints_map_hom ((diagonal true).map m) (𝟙 (toHo p.obj p.val.1))
      let e : (forgetHo m.hom).obj (toHo p.obj p.val.1) = toHo q.obj q.val.1 :=
        congrArg Prod.fst m.map_val
      have h' := map_id_conjugated (forgetHo m.hom) e
      exact (congrArg (hoHomEquiv q.obj q.val.1 q.val.1) h').trans h.symm

/-- An actual isomorphism between the given endpoints in the ordinary
category underlying the localized enrichment. -/
abbrev isoWitnesses : Pairs V ⥤ Type w :=
  testEqualities (composeCandidates true) (identityCandidates true)
    (composeCandidates false) (identityCandidates false)

def localizedIsoEquiv (C : Enr (V := V)) (a b : C) :
    isoWitnesses.obj (pairs.elementsMk C (a,b)) ≃
      (toHo C a ≅ toHo C b) where
  toFun x :=
    { hom := (hoHomEquiv C a b).symm x.val.1
      inv := (hoHomEquiv C b a).symm x.val.2
      hom_inv_id := (hoHomEquiv C a a).injective x.prop.1
      inv_hom_id := (hoHomEquiv C b b).injective x.prop.2 }
  invFun i :=
    ⟨(hoHomEquiv C a b i.hom, hoHomEquiv C b a i.inv),
      by change hoHomEquiv C a a (_ ≫ _) = hoHomEquiv C a a (𝟙 _)
         simp only [Equiv.symm_apply_apply, i.hom_inv_id],
      by change hoHomEquiv C b b (_ ≫ _) = hoHomEquiv C b b (𝟙 _)
         simp only [Equiv.symm_apply_apply, i.inv_hom_id]⟩
  left_inv x := Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))
  right_inv i := Iso.ext (Equiv.symm_apply_apply _ _)

end

end HigherToposTheory.EnrichedModel
