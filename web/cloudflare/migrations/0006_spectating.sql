-- Old matches never acquire an audience.
ALTER TABLE matches ADD COLUMN audience TEXT NOT NULL DEFAULT 'none' CHECK(audience IN ('public','friends','none'));
ALTER TABLE matches ADD COLUMN host_seat INTEGER NOT NULL DEFAULT 0 CHECK(host_seat IN (0,1));
CREATE INDEX matches_live ON matches(audience,updated);
