module

public import HigherToposTheory.Chapter7.GeometricPointEtaleDescent

/-! The actual geometric stalk is evaluation on the named chart. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u
variable (K : Type u) [Field K] [IsSepClosed K]

abbrev etalePoint : (etaleTopology K).Point :=
  Scheme.pointSmallEtale (𝟙 (base K))

/-- The spectrum of the separably closed base field detects covers by itself. -/
theorem etalePoint_conservative :
    (ObjectProperty.ofObj (fun _ : Unit ↦ etalePoint K)).IsConservativeFamilyOfPoints := by
  apply Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ 𝟙 (base K))
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨(), x, rfl⟩

abbrev toFiber {T : (base K).Etale} (f : point K ⟶ T) : (etalePoint K).fiber.obj T :=
  (Scheme.Etale.forget (base K)).map f

def fiberChart {T : (base K).Etale} (x : (etalePoint K).fiber.obj T) : point K ⟶ T :=
  (Scheme.Etale.forget (base K)).preimage
    (show (Scheme.Etale.forget (base K)).obj (point K) ⟶
      (Scheme.Etale.forget (base K)).obj T from x)

theorem toFiber_fiberChart {T : (base K).Etale} (x : (etalePoint K).fiber.obj T) :
    toFiber K (fiberChart K x) = x :=
  Functor.map_preimage _ _

theorem fiberChart_toFiber {T : (base K).Etale} (f : point K ⟶ T) :
    fiberChart K (toFiber K f) = f :=
  (Scheme.Etale.forget (base K)).preimage_map f

theorem fiberChart_map {T U : (base K).Etale} (g : T ⟶ U) (x : (etalePoint K).fiber.obj T) :
    fiberChart K ((etalePoint K).fiber.map g x) = fiberChart K x ≫ g := by
  apply (Scheme.Etale.forget (base K)).map_injective
  change toFiber K (fiberChart K ((etalePoint K).fiber.map g x)) =
    (Scheme.Etale.forget (base K)).map (fiberChart K x ≫ g)
  rw [toFiber_fiberChart, Functor.map_comp]
  change x ≫ (Scheme.Etale.forget (base K)).map g =
    toFiber K (fiberChart K x) ≫ (Scheme.Etale.forget (base K)).map g
  rw [toFiber_fiberChart]

set_option backward.isDefEq.respectTransparency false in
/-- Stalk comparison on the actual étale site, for simplicial presheaves in the base universe.
The arrow to the stalk is the germ of the identity section of the point chart. -/
def stalkEvaluationIso :
    (evaluation ((base K).Etale)ᵒᵖ SSet.{u}).obj (op (point K)) ≅
      (etalePoint K).presheafFiber (A := SSet.{u}) := by
  let Φ := etalePoint K
  let x := toFiber K (𝟙 (point K))
  let η := Φ.toPresheafFiberNatTrans (point K) x (A := SSet.{u})
  have iso (P : (base K).Etaleᵒᵖ ⥤ SSet.{u}) : IsIso (η.app P) := by
    let φ (T : (base K).Etale) (t : Φ.fiber.obj T) := P.map (fiberChart K t).op
    have w {T U : (base K).Etale} (g : T ⟶ U) (t : Φ.fiber.obj T) :
        P.map g.op ≫ φ T t = φ U (Φ.fiber.map g t) := by
      rw [← P.map_comp, ← op_comp]
      exact congrArg (fun j ↦ P.map j.op) (fiberChart_map K g t).symm
    let d := Φ.presheafFiberDesc φ (@w)
    refine ⟨d, ?_, ?_⟩
    · change Φ.toPresheafFiber (point K) x P ≫ d = 𝟙 _
      refine (Φ.toPresheafFiber_presheafFiberDesc φ (@w) (point K) x).trans ?_
      change P.map (fiberChart K (toFiber K (𝟙 (point K)))).op = 𝟙 _
      rw [fiberChart_toFiber, op_id, P.map_id]
    · apply Φ.presheafFiber_hom_ext
      intro T t
      change Φ.toPresheafFiber T t P ≫ d ≫ Φ.toPresheafFiber (point K) x P =
        Φ.toPresheafFiber T t P ≫ 𝟙 _
      rw [Φ.toPresheafFiber_presheafFiberDesc_assoc φ (@w) T t, Category.comp_id]
      change P.map (fiberChart K t).op ≫ Φ.toPresheafFiber (point K) x P = _
      rw [Φ.toPresheafFiber_w]
      congr 1
      change (Scheme.Etale.forget (base K)).map (𝟙 (point K)) ≫ toFiber K (fiberChart K t) = t
      exact (congrArg (fun g ↦ g ≫ toFiber K (fiberChart K t))
        ((Scheme.Etale.forget (base K)).map_id (point K))).trans
          ((Category.id_comp _).trans (toFiber_fiberChart K t))
  exact NatIso.ofComponents (fun P ↦ @asIso _ _ _ _ _ (iso P)) (fun f ↦ η.naturality f)

def restrictSimplicialPresheaf : ((base K).Etaleᵒᵖ ⥤ SSet.{u}) ⥤
    (Chart.{u}ᵒᵖ ⥤ SSet.{u}) :=
  (whiskeringLeft _ _ _).obj (inclusion K).op

/-- Taking the actual étale stalk agrees with restriction and evaluation on the named basis. -/
def stalkRestrictionIso :
    restrictSimplicialPresheaf K ⋙ (evaluation Chart.{u}ᵒᵖ SSet.{u}).obj (op star) ≅
      (etalePoint K).presheafFiber (A := SSet.{u}) :=
  stalkEvaluationIso K

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
