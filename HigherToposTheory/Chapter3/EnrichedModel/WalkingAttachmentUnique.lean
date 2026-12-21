module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentDescLegs

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
attribute [local instance] enrichedCategory

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

noncomputable section

variable {S T : V} {C D : EnrichedCat.{w,u,w} V}
    (i : S ⟶ T) (p : walkingArrow S ⟶ C)

variable {f : C ⟶ D} {g : walkingArrow T ⟶ D}
    (comm : walkingArrowMap i ≫ g = p ≫ f)

theorem attachmentDesc_unique (m : attachment i p ⟶ D)
    (hl : attachmentNew i p ≫ m = g) (hr : attachmentOld i p ≫ m = f) :
    m = attachmentDesc i p comm := by
  subst f
  refine EnrichedFunctor.ext V (F := m) (G := attachmentDesc i p comm) (fun _ => rfl) ?_
  intro x y
  let G : Over (enrichment i (attaching p)) (inferInstance : EnrichedCategory V D) m.obj :=
    ⟨m.map, m.map_id, m.map_comp⟩
  let t₀ := generator i (attaching p) ≫ G.map (src p) (tgt p)
  let z₀ : attachment i p := (src p : C)
  let z₁ : attachment i p := (tgt p : C)
  let H₀ := m.obj z₀ ⟶[V] m.obj z₁
  let H₁ := g.obj Obj.source ⟶[V] g.obj Obj.target
  let e : H₀ = H₁ := congrArg₂ (fun x y : D => x ⟶[V] y)
    (congrArg (fun z : walkingArrow T ⟶ D => z.obj Obj.source) hl)
    (congrArg (fun z : walkingArrow T ⟶ D => z.obj Obj.target) hl)
  have eq : t₀ ≫ eqToHom e = g.map Obj.source Obj.target :=
    enrichedFunctor_map_eq hl Obj.source Obj.target
  have gen : t₀ = targetGenerator i p comm := by
    calc
      t₀ = t₀ ≫ 𝟙 H₀ := (Category.comp_id _).symm
      _ = t₀ ≫ (eqToHom e ≫ eqToHom e.symm) := by rw [eqToHom_trans, eqToHom_refl]
      _ = (t₀ ≫ eqToHom e) ≫ eqToHom e.symm := (Category.assoc _ _ _).symm
      _ = g.map Obj.source Obj.target ≫ eqToHom e.symm := congrArg (· ≫ eqToHom e.symm) eq
      _ = targetGenerator i p comm := rfl
  refine (Category.comp_id (m.map x y)).trans ?_
  exact desc_unique (toOver (attachmentOld i p ≫ m)) (targetGenerator i p comm)
    (targetGenerator_restrict i p comm) G (fun v z => rfl) gen x y

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
